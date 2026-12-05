# per kind, tick, head: share mass by the source's distance back from the open place (millionths summed, then normalized per place)
BEGIN { FS = "\t"; while ((getline l < "rows_kind.tsv") > 0) { split(l, x, "\t"); kind[x[1]] = x[2] } }
{ r = $1; t = $2; h = $3; p = $4; s = $5; m = $6; d = p - s
  b = (d < 0) ? "ahead" : (d == 0) ? "self" : (d == 1) ? "1" : (d == 2) ? "2" : (d <= 5) ? "3-5" : (d <= 15) ? "6-15" : (d >= 28 && d <= 30) ? "28-30" : (d <= 31) ? "16-31" : (d <= 127) ? "32-127" : "128+"
  key = kind[r] SUBSEP t SUBSEP h; mass[key, b] += m; tot[key] += m; seen[key, r, p] = 1 }
END { for (k in tot) { split(k, z, SUBSEP); printf "%s\t%s\t%s", z[1], z[2], z[3]
      n = split("self 1 2 3-5 6-15 16-31 28-30 32-127 128+ ahead", B, " ")
      for (i = 1; i <= n; i++) printf "\t%s=%.3f", B[i], mass[k, B[i]] / tot[k]; printf "\n" } }
