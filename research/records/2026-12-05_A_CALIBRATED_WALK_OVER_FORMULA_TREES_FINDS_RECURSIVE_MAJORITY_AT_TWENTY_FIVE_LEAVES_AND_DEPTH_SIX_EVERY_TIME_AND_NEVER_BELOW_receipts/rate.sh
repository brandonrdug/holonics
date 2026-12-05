#!/bin/bash
# success count per fixed budget: run K independent seeds of S seconds each at L leaves, mode M, start ST
L=$1; S=$2; K=$3; M=$4; ST=$5
found=0
for s in $(seq 1 $K); do
  out=$(./fsearch $L $S $((1000+s)) $M $ST 0)
  case "$out" in FOUND*) found=$((found+1));; esac
done
echo "L=$L mode=$M start=$ST: found in $found of $K runs of $S s"
