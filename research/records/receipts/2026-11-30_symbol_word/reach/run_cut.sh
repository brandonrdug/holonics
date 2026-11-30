#!/bin/bash
# At a saved state: the code of the answer's items under the law and under a ruler's cut before the answer's first place that lets
# across nothing, one path alone, or every path but one (read-reach, a host ruler; the state is read, never written).
#   run_cut.sh STATE TAG
S=${S:?the folder holding reach/ and the stand-in driver library}
U=${U:?the folder holding the staged inputs}; UN=$U/wt/section-edge/.local/run/gsm8k/UNITS0; KY=$U/wt/field-card/.local/run/KEYS8; CD=$U/wt/lead/.local/run/wave/CODEC_M
ST=$1; TAG=$2
export LD_LIBRARY_PATH=$S/nocard2; B=${B:?the athena binary}
cd $S/reach
sha=$(sha256sum $ST | cut -d' ' -f1)
for mv in copy:15 reverse:18; do move=${mv%%:*}; C=${mv##*:}; out=out_${move}_$TAG; rm -rf $out
  $B host complete-language read-reach $UN b438ff77a9eb70d7c5a1aafad3463b99ef2b5c8e36d4ca5eca49abb23873b333 $KY 633ddcd64a096e33024e9b2ac17eaad30af9d27c484109705f36fd5be208811c $CD d13e4960f90a664c30b25d7743e020621018b2f1e9853238a9cef73a7d4807a0 rows_$move.tsv $(sha256sum rows_$move.tsv | cut -d' ' -f1) $ST $sha $out law cut:$C:0 cut:$C:64 cut:$C:2 cut:$C:1 cut:$C:4 cut:$C:94 cut:$C:93 cut:$C:91 cut:$C:31 cut:$C:95 > log_${move}_$TAG.txt 2>&1 || tail -2 log_${move}_$TAG.txt
  echo "== $TAG $move (state sha256 ${sha:0:12})"; python3 reach_table.py rows_$move.tsv $out/codes.tsv $C law nothing sharp-only circles-only moments-only near-only law-less-moments law-less-circles law-less-near law-less-sharp law-by-mask
done
