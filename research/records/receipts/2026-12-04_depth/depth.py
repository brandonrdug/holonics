#!/usr/bin/env python3
"""Where her long answers break, place by place (a ruler; the lead, December 4): her plain writes of `a * b = ` (b one digit) and
`a + b = `, written by write-next, the answer's first line read against the reference. She writes an answer from its leading digit down,
while a carry flows from the units up, so the digit at place k (0 = units) waits on a chain of k places she has not yet written. For each
answer of the right length: each place right or not, by its place from the units; for a wrong digit at place k of a product, whether it
is a_k b + c (mod 10) for some carry c (the place's own product right and its carry wrong) and whether the carry it implies is the true
carry into the place below's (the chain cut one place short). usage: depth.py DIR..."""
import sys, collections
for d in sys.argv[1:]:
    right = collections.defaultdict(lambda: [0, 0]); length = collections.Counter(); kinds = collections.Counter()
    for l in open(f"{d}/forms.written", errors="replace"):
        r = l.rstrip("\n").split("\t"); k = r[0].split(":")[1]
        if not (k.startswith("product") or k == "sum"): continue
        q = r[1]; ans = r[3]; got = r[2].split("\\n")[0]
        op = "*" if "*" in q else "+"; a, b = [int(x) for x in q.replace("=", "").split(op)]
        length[(k, len(got) == len(ans))] += 1
        if len(got) != len(ans): continue
        n = len(ans)
        # carries into each place for the product a*b with b one digit, and for the sum
        A = [int(c) for c in str(a)[::-1]]; B = [int(c) for c in str(b)[::-1]]
        carry = [0]
        for i in range(n):
            if op == "*": t = (A[i] if i < len(A) else 0) * b + carry[-1]
            else: t = (A[i] if i < len(A) else 0) + (B[i] if i < len(B) else 0) + carry[-1]
            carry.append(t // 10)
        for j in range(n):
            place = n - 1 - j; ok = got[j] == ans[j]; right[(k, place)][0] += ok; right[(k, place)][1] += 1
            if not ok and op == "*" and 2 <= place < len(A) and got[j].isdigit():
                gd = int(got[j]); own = A[place] * b; short = (A[place - 1] * b) // 10       # the carry from the place below's own product
                if gd == own % 10: why = "its own product, no carry"
                elif gd == (own + short) % 10: why = "the carry of the place below's product alone (the chain cut one place short)"
                elif gd == int(ans[j - 1]) if j > 0 else False: why = "the digit written before it repeated"
                elif j + 1 < n and gd == int(ans[j + 1]): why = "the true digit of the place below"
                else: why = "none of these"
                kinds[(k, why)] += 1
    print(d)
    for k in sorted(set(x[0] for x in right)):
        n_ok, n_bad = length[(k, True)], length[(k, False)]
        places = sorted(p for (kk, p) in right if kk == k)
        print(f"  {k:12s} right length {n_ok}/{n_ok + n_bad};  right by place from the units: " +
              "  ".join(f"{p}:{right[(k, p)][0]}/{right[(k, p)][1]}" for p in places))
    for (k, why), c in sorted(kinds.items()): print(f"    {k} wrong digits: {why} {c}")
