import re, sys
diet = b"".join(open(f"data/diet_{r}.bin","rb").read() for r in ("prose","lean","rust")).decode("utf-8","replace")
vocab = set(w.lower() for w in re.findall(r"[A-Za-z]{3,}", diet))
for p in sys.argv[1:]:
    t = open(p, errors="replace").read()
    for reg in ("prose","lean","rust"):
        ws = []
        for m in re.finditer(r"--- %s \d SHE WROTE\n(.*?)\n\n--- |--- %s \d SHE WROTE\n(.*?)\n\n## " % (reg, reg), t, re.S):
            body = m.group(1) or m.group(2) or ""
            ws += re.findall(r"[A-Za-z]{3,}", body)
        ok = sum(1 for w in ws if w.lower() in vocab)
        print(p, reg, "letter runs of 3 or more:", len(ws), "that are words of the diet:", ok)
