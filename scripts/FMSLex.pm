package FMSLex;
# The one Lean lexer of the gate, shared by scripts/stmt-hashes.pl (code digests) and
# scripts/scan.pl (sorry, axiom and build-time code scan).
#
# strip_comments($chars, %opt) takes decoded text and returns it with every comment
# removed (doc comments `/-- -/`, module docs `/-! -/`, nested block comments `/- -/`,
# line comments `--`). The text is read left to right in one pass, as Lean reads it, so
# a `/-` inside a line comment or a string literal does not open a comment and a `--`
# inside a string literal does not start one. Block comment characters become spaces;
# newlines are kept, so every remaining token keeps its line and column.
#
# Options:
#   strings => 'keep'   (default) copy string, char, raw-string and «guillemet» literals
#                       verbatim;
#   strings => 'blank'  replace the contents of string, char and raw-string literals by
#                       spaces (newlines kept); «guillemet» identifiers stay verbatim;
#   multiline => 0      (default) a string, raw-string or guillemet literal spanning lines
#                       is an error; with 1 it is allowed.
#
# Returns undef, with the reason in $FMSLex::error, if a comment or literal is unclosed,
# a literal spans lines (multiline => 0), or the text contains an interpolated string
# (`s!"..."`, `m!"..."`, any `!"`), whose `{...}` parts are code and are not tokenised.
use strict;
use warnings;
use Exporter 'import';
our @EXPORT_OK = qw(strip_comments $idchar);
our $error;

# Identifier characters: a quote after one of these is part of a name (`M'`), not a char
# literal. Covers letters (incl. Greek), digits, `_`, `!`, `?`, `'` and sub/superscripts.
our $idchar = qr/[\p{L}\p{N}_!?'\x{2080}-\x{209C}\x{1D62}-\x{1D6A}\x{2C7C}]/;

sub fail { $error = $_[0]; return undef; }

sub strip_comments {
    my ($s, %opt) = @_;
    my $blank = ($opt{strings} // 'keep') eq 'blank';
    my $multi = $opt{multiline} // 0;
    $error = undef;
    my $out = '';
    my $prev = '';      # the source character before the current position
    my $lastns = '';    # the last non-whitespace source character before it
    # One left-to-right pass with \G-anchored matches (linear in the length of $s).
    pos($s) = 0;
    my $line = sub { 1 + ($out =~ tr/\n//) };
    my $seen = sub {    # update $prev and $lastns after consuming the source text $_[0]
        my ($t) = @_;
        return if $t eq '';
        $prev = substr($t, -1);
        $lastns = $1 if $t =~ /(\S)\s*\z/;
    };
    my $literal = sub {    # the literal text $t, verbatim or blanked
        my ($t, $open, $close) = @_;
        return fail("literal spanning lines at line @{[$line->()]}") if !$multi && $t =~ /\n/;
        return $t unless $blank;
        my $mid = substr($t, $open, length($t) - $open - $close);
        $mid =~ s/[^\n]/ /g;
        return substr($t, 0, $open) . $mid . substr($t, length($t) - $close);
    };
    while (pos($s) < length $s) {
        if ($s =~ /\G(--[^\n]*)/gc) {                         # line comment
            $seen->($1);
        } elsif ($s =~ /\G\/-/gc) {                           # (nested) block comment
            my $depth = 1;
            $out .= '  ';
            while ($depth > 0) {
                if ($s =~ /\G\/-/gc) { $depth++; $out .= '  '; }
                elsif ($s =~ /\G-\//gc) { $depth--; $out .= '  '; }
                elsif ($s =~ /\G([^\/\-]+|.)/gcs) { (my $t = $1) =~ s/[^\n]/ /g; $out .= $t; }
                else { return fail("unclosed comment"); }
            }
            $prev = '/'; $lastns = '/';
        } elsif ($s =~ /\G"/gc) {                             # string literal
            # Interpolated strings (`s!"..{e}.."`, `m!"`, `f!"`, ...) can contain code, and
            # so comments and nested strings, inside `{...}`. Not tokenised: give up.
            return fail("interpolated string at line @{[$line->()]}") if $lastns eq '!';
            $s =~ /\G((?:[^"\\]++|\\.)*+)"/gcs
              or return fail("unclosed string at line @{[$line->()]}");
            my $t = $literal->(qq{"$1"}, 1, 1);
            return undef unless defined $t;
            $out .= $t; $seen->($t =~ /\n/ ? "\n\"" : '"');
        } elsif ($prev !~ $idchar && $s =~ /\Gr(#*)"/gc) {    # raw string
            my $h = $1;
            $s =~ /\G(.*?)"\Q$h\E/gcs or return fail("unclosed raw string at line @{[$line->()]}");
            my $t = $literal->(qq{r$h"$1"$h}, length($h) + 2, length($h) + 1);
            return undef unless defined $t;
            $out .= $t; $seen->(qq{"$h});
        } elsif ($prev !~ $idchar
                 && $s =~ /\G('(?:\\(?:u\{[0-9a-fA-F]+\}|x[0-9a-fA-F]{2}|.)|[^\\\n])')/gc) {  # char literal
            $out .= $blank ? "'" . (' ' x (length($1) - 2)) . "'" : $1;
            $seen->($1);
        } elsif ($s =~ /\G\x{AB}/gc) {                        # «guillemet identifier»
            $s =~ /\G([^\x{BB}]*)\x{BB}/gc or return fail("unclosed guillemet at line @{[$line->()]}");
            return fail("guillemet spanning lines at line @{[$line->()]}") if !$multi && $1 =~ /\n/;
            $out .= "\x{AB}$1\x{BB}"; $seen->("\x{BB}");
        } elsif ($s =~ /\G([^\-\/"r'\x{AB}]+|.)/gcs) {      # anything else
            $out .= $1; $seen->($1);
        }
    }
    return $out;
}

1;
