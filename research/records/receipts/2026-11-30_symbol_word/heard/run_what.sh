#!/bin/bash
# run_what.sh STATE TAG ROWS...   (read-reach, the law, a host ruler; one process a rows file)
S=${S:?the folder holding reach/ and the stand-in driver library}
U=${U:?the folder holding the staged inputs}; UN=$U/wt/section-edge/.local/run/gsm8k/UNITS0; KY=$U/wt/field-card/.local/run/KEYS8; CD=$U/wt/lead/.local/run/wave/CODEC_M
ST=$1; TAG=$2; shift 2
export LD_LIBRARY_PATH=$S/nocard2; B=${B:?the athena binary}
cd $S/reach; sha=$(sha256sum $ST | cut -d' ' -f1)
for rows in "$@"; do out=out_${TAG}_${rows%.tsv}; rm -rf $out
  ( T0=$(date +%s); $B host complete-language read-reach $UN b438ff77a9eb70d7c5a1aafad3463b99ef2b5c8e36d4ca5eca49abb23873b333 $KY 633ddcd64a096e33024e9b2ac17eaad30af9d27c484109705f36fd5be208811c $CD d13e4960f90a664c30b25d7743e020621018b2f1e9853238a9cef73a7d4807a0 $rows $(sha256sum $rows | cut -d' ' -f1) $ST $sha $out law > log_${TAG}_${rows%.tsv}.txt 2>&1; tail -1 log_${TAG}_${rows%.tsv}.txt; echo "$(( $(date +%s) - T0 )) s $rows" ) &
done
wait; date -u
