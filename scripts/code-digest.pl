#!/usr/bin/env perl
# Print the SHA-256 code digest of one Lean file: its text with every comment removed by
# the shared lexer scripts/FMSLex.pm (strings kept verbatim, multi-line literals allowed),
# trailing whitespace removed and blank lines dropped, as for statement code digests in
# scripts/stmt-hashes.pl. Docstring and comment edits leave it unchanged; any code edit
# changes it. Exits 1, printing nothing, if the file is not valid UTF-8 or cannot be lexed.
use strict;
use warnings;
use Digest::SHA qw(sha256_hex);
use Encode qw(decode encode);
use FindBin;
use lib $FindBin::RealBin;
use FMSLex qw(strip_comments);

@ARGV == 1 or die "usage: $0 FILE\n";
open(my $fh, '<:raw', $ARGV[0]) or die "cannot read $ARGV[0]: $!\n";
local $/;
my $raw = <$fh>;
close $fh or die "cannot finish reading $ARGV[0]: $!\n";
my $chars = eval { decode('UTF-8', $raw, Encode::FB_CROAK) };
defined $chars or die "$ARGV[0]: invalid UTF-8\n";
my $code = strip_comments($chars, multiline => 1);
defined $code or die "$ARGV[0]: $FMSLex::error\n";
my @lines = grep { /\S/ } map { s/\s+$//r } split /\n/, $code, -1;
print sha256_hex(encode('UTF-8', join("\n", @lines))), "\n";
