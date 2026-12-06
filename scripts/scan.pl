#!/usr/bin/env perl
# Print "<kind> <file>:<line> <token>" for every forbidden token in the given Lean files,
# outside comments, docstrings and string literals (removed by the shared lexer
# scripts/FMSLex.pm, which reads strings and line comments before block comments, as
# Lean does). Kinds:
#   sorry     `sorry`, `admit`, `sorryAx`, `admitGoal`;
#   axiom     the token `axiom`, anywhere on a line;
#   build     code that runs at build time, extends the elaborator or reaches the
#             environment, the file system or the kernel switches (@BUILD below);
#   lexerror  the file cannot be lexed (unclosed comment or literal, interpolated string,
#             invalid UTF-8); token is `-`, the line 0.
# Tokens are matched with identifier boundaries (a letter, digit, `_` or `'` on neither
# side), so `Foo.sorry` and `IO.FS.readFile` match, `sorry_free` does not. A trailing
# `!` or `?` is not a boundary (`#eval!` matches `#eval`).
use strict;
use warnings;
use Encode qw(decode);
use FindBin;
use lib $FindBin::RealBin;
use FMSLex qw(strip_comments);

my @SORRY = qw(sorry admit sorryAx admitGoal);
my @AXIOM = qw(axiom);
# Build-time code: the commands that run or add code at elaboration time, including
# `run_elab`, `run_meta` (variants of `run_cmd`), `macro` (a macro can assemble any
# command, `#eval` included, without writing
# its keyword), and the names through which evaluated code reaches the environment or the
# system: `Lean` (also `open Lean`), `Environment`, `IO`, `EIO`, `BaseIO` and the
# elaboration monads. `#eval!` matches `#eval`.
our @BUILD = (qw(initialize builtin_initialize elab elab_rules macro macro_rules syntax
                 addDecl addAndCompile Lean.Environment Environment Lean unsafe
                 implemented_by extern debug.skipKernelTC IO.Process IO.FS IO EIO BaseIO
                 CoreM MetaM TermElabM TacticM CommandElabM modifyEnv setEnv
                 run_cmd run_elab run_meta),
              '#eval', 'set_option debug.');

my $edge = qr/[\p{L}\p{N}_'\x{2080}-\x{209C}\x{1D62}-\x{1D6A}\x{2C7C}]/;
sub pattern {    # identifier boundaries on the sides where the token has an identifier character
    my @alts = map {
        my $t = quotemeta;
        $t =~ s/\\ /\\s+/g;
        ($_ =~ /^$edge/ ? "(?<!$edge)" : '') . $t . ($_ =~ /$edge\z/ ? "(?!$edge)" : '')
    } sort { length $b <=> length $a } @_;
    my $alt = join '|', @alts;
    return qr/($alt)/;
}
my %pat = (sorry => pattern(@SORRY), axiom => pattern(@AXIOM), build => pattern(@BUILD));

for my $file (@ARGV) {
    open(my $fh, '<:raw', $file) or die "cannot read $file: $!";
    local $/;
    my $raw = <$fh>;
    close $fh or die "cannot finish reading $file: $!";
    my $src = eval { decode('UTF-8', $raw, Encode::FB_CROAK) };
    my $why = defined $src ? undef : 'invalid UTF-8';
    $src = strip_comments($src, strings => 'blank', multiline => 1) if defined $src;
    $why //= $FMSLex::error unless defined $src;
    if (!defined $src) {
        print "lexerror $file:0 - ($why)\n";
        next;
    }
    my $n = 0;
    for my $line (split /\n/, $src, -1) {
        $n++;
        for my $kind (qw(sorry axiom build)) {
            while ($line =~ /$pat{$kind}/g) {
                (my $tok = $1) =~ s/\s+/_/g;
                print "$kind $file:$n $tok\n";
            }
        }
    }
}
