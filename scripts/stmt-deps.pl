#!/usr/bin/env perl
# Read the output of `lake env lean scripts/StmtDeps.lean` (see that file) on stdin and
# print "<full name>  <sha256>" for every statement: the SHA-256 of the sorted lines
# "<constant> <sha256 of its serialisation>" over its dependency closure.
#
# Exits 1, printing nothing on stdout, if the input is malformed or incomplete: no final
# `DONE n` line, n different from the number of statements, a closure constant without a
# serialisation, a serialisation whose length does not match its header, or a `NODEF` line
# (a dependency whose body Lean did not expose, so the fingerprint would miss it), or a
# `BADSTMT` line (a `..._stmt` constant outside FMS.Statements, see StmtDeps.lean).
use strict;
use warnings;
use Digest::SHA qw(sha256_hex);

binmode STDIN, ':raw';
my (%digest, @stmts, $done);
my $bad = 0;
sub bad { print STDERR "stmt-deps: $_[0]\n"; $bad = 1; }

while (my $line = <STDIN>) {
    defined $done and bad("record after DONE");
    chomp $line;
    if ($line =~ /^CONST (\S+) (\d+)$/) {
        my ($name, $len) = ($1, $2);
        my $body = <STDIN>;
        defined $body or do { bad("truncated serialisation of $name"); last };
        chomp $body;
        # The length Lean reports counts characters; compare after UTF-8 decoding.
        my $chars = $body;
        utf8::decode($chars);
        length($chars) == $len or bad("serialisation of $name has the wrong length");
        exists $digest{$name} and bad("constant $name serialised twice");
        $digest{$name} = sha256_hex("$name\n$body");
    } elsif ($line =~ /^STMT (\S+) (.*)$/) {
        push @stmts, [$1, [split ' ', $2]];
    } elsif ($line =~ /^BADSTMT (.*)$/) {
        bad("not a statement: $1");
    } elsif ($line =~ /^RENAMECLASH (.*)$/) {
        bad("renaming not injective: $1");
    } elsif ($line =~ /^NODEF (\S+)$/) {
        bad("the body of $1 is not available; cannot fingerprint statements using it");
    } elsif ($line =~ /^DONE (\d+)$/) {
        $done = $1;
    } elsif ($line =~ /\S/) {
        bad("unexpected output: " . substr($line, 0, 200));
    }
}
defined $done or bad("no DONE line (did StmtDeps.lean fail?)");
defined $done && $done != @stmts and bad("DONE $done but " . scalar(@stmts) . " statements");
my @out;
for my $s (@stmts) {
    my ($name, $deps) = @$s;
    (grep { $_ eq $name } @$deps) or bad("$name missing from its own closure");
    my @lines;
    for my $d (sort @$deps) {
        exists $digest{$d} or do { bad("$name depends on $d, which was not serialised"); next };
        push @lines, "$d $digest{$d}";
    }
    # Only the canonical source scanner identifiers need a short-name lookup.
    $name =~ s/^r\.sFMS\.sStatements\.s([A-Za-z0-9_']+_stmt)$/FMS.Statements.$1/;
    push @out, sprintf("%s  %s\n", $name, sha256_hex(join("\n", @lines)));
}
exit 1 if $bad;
print @out;
