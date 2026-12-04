#!/usr/bin/env perl
# Print "<source sha256>  <name>  <file>:<line>  <code sha256>" for every frozen-statement
# candidate `def <name>_stmt` in the given Lean files.
#
# A statement block is its docstring (if it ends on the line directly above the
# `def`) plus the `def` line plus every following line up to, not including, the
# next non-blank line that starts in column 0.
#
# Source hash: SHA-256 of the block (as bytes) with whitespace collapsed, so
# re-indenting does not unfreeze a statement; any other edit does, including edits to
# the docstring (it quotes the TeX statement).
#
# Code hash: SHA-256 of the block with every comment removed by the shared lexer
# scripts/FMSLex.pm (doc comments `/-- -/`,
# module docs `/-! -/`, nested block comments `/- -/`, line comments `--`), so it is
# unchanged by documentation edits and changed by any edit to the code. String, char,
# raw-string and «guillemet» literals are copied verbatim (a `--` inside them is not a
# comment). Comment characters become spaces and newlines are kept, so every remaining
# token keeps its line and column (Lean's parser is sensitive to columns); then trailing
# whitespace is removed and blank lines are dropped. Nothing else is normalised. If a
# literal spans multiple lines, a comment or literal is unclosed, the block contains an interpolated
# string (`s!"..."`, `m!"..."`, any `!"`), or it is not valid UTF-8, the code hash is
# `ERR`. check.sh then never refreezes the statement as docs-only (it needs --freeze).
#
# With FMS_RENAME_INVERSE=FILE in the environment (scripts/check.sh --rename), FILE holds the
# normalised renaming map of scripts/rename-map.py (lines `OLD NEW`), and the code hash is
# computed after replacing every identifier token NEW in the code text by OLD (a token is a
# maximal run of identifier characters, so `.` separates components). If the code text
# still contains a token OLD, the inverse renaming would not be injective and the code hash
# is `CLASH`. The source hash is unaffected.
#
# With FMS_SHOW_CODE=1 in the environment, the hashed code text of each block is also
# printed on stderr (for checking what the code hash covers).
use strict;
use warnings;
use Digest::SHA qw(sha256_hex);
use Encode qw(decode encode);
use FindBin;
use lib $FindBin::RealBin;
use FMSLex qw(strip_comments $idchar);

# Inverse renaming (NEW -> OLD) and the set of OLD names, if FMS_RENAME_INVERSE is set.
my (%inverse, %old, $newre, $oldre);
if (defined $ENV{FMS_RENAME_INVERSE}) {
    open(my $mh, '<', $ENV{FMS_RENAME_INVERSE}) or die "cannot read $ENV{FMS_RENAME_INVERSE}: $!";
    while (my $line = <$mh>) {
        my @f = split ' ', $line;
        next unless @f;
        die "bad renaming map line: $line" unless @f == 2;
        my ($o, $n) = @f;
        $inverse{$n} = $o;
        $old{$o} = 1;
    }
    close $mh;
    die "empty renaming map\n" unless %inverse;
    my $alt = sub { join '|', map { quotemeta } sort { length $b <=> length $a or $a cmp $b } @_ };
    $newre = qr/(?<!$idchar)(@{[$alt->(keys %inverse)]})(?!$idchar)/;
    $oldre = qr/(?<!$idchar)(?:@{[$alt->(keys %old)]})(?!$idchar)/;
}

# The block's code with comments blanked out (scripts/FMSLex.pm), trailing whitespace
# removed and blank lines dropped; undef if something is not closed.
sub code_text {
    my $out = strip_comments($_[0]);
    return undef unless defined $out;
    my @lines = grep { /\S/ } map { s/\s+$//r } split /\n/, $out, -1;
    my $text = join("\n", @lines);
    if (defined $newre) {
        return 'CLASH' if $text =~ $oldre;
        $text =~ s/$newre/$inverse{$1}/g;
    }
    return $text;
}

for my $file (@ARGV) {
    open(my $fh, '<', $file) or die "cannot read $file: $!";
    my @l = <$fh>;
    close $fh;
    for my $i (0 .. $#l) {
        next unless $l[$i] =~ /^(?:noncomputable\s+)?def\s+([A-Za-z0-9_.']+_stmt)\b/;
        my $name = $1;
        $name =~ s/.*\.//;
        my $start = $i;
        if ($i > 0 && $l[$i - 1] =~ /-\/\s*$/) {
            my $j = $i - 1;
            $j-- while $j > 0 && $l[$j] !~ /^\s*\/--/;
            $start = $j if $l[$j] =~ /^\s*\/--/;
        }
        my $end = $i + 1;
        $end++ while $end <= $#l && ($l[$end] =~ /^\s*$/ || $l[$end] =~ /^\s/);
        my $raw = join('', @l[$start .. $end - 1]);
        my $text = $raw;
        $text =~ s/\s+/ /g;
        $text =~ s/^ | $//g;
        my $chars = eval { decode('UTF-8', $raw, Encode::FB_CROAK) };
        my $code = defined $chars ? code_text($chars) : undef;
        if ($ENV{FMS_SHOW_CODE}) {
            print STDERR "=== $name\n", (defined $code ? encode('UTF-8', $code) : 'ERR'), "\n";
        }
        printf "%s  %s  %s:%d  %s\n", sha256_hex($text), $name, $file, $i + 1,
          !defined $code ? 'ERR' : $code eq 'CLASH' ? 'CLASH' : sha256_hex(encode('UTF-8', $code));
    }
}
