import sys, collections
kinds = ["sum", "difference", "product-w1", "product-w2", "product-w3", "product-w4", "product-w5", "copy-lowercase", "reverse-lowercase", "copy-brackets"]
print("panel".ljust(34) + " ".join(k.replace("product-", "p").replace("-lowercase", "-lc").replace("-brackets", "-br").rjust(8) for k in kinds))
for d in sys.argv[1:]:
    w, n = collections.Counter(), collections.Counter()
    for l in open(f"{d}/forms.written", newline="\n", errors="replace"):
        r = l.rstrip("\n").split("\t")
        k = r[0].split(":")[1]; n[k] += 1; w[k] += r[2] == r[3] or r[2].startswith(r[3] + "\\n")
    print(d.ljust(34) + " ".join(f"{w[k]}/{n[k]}".rjust(8) for k in kinds))
