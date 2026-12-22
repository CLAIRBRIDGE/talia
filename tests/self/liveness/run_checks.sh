#!/bin/bash
# Run locally: run_checks.sh <native|tlc|mut> <out dir> [talia binary].
# Each check takes the self-model lock on its own and has a 600 s limit.
set -u
mode=$1
mkdir -p "$2"
out=$(cd "$2" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
bin=${3:-$here/../../../target/release/talia}
# The model file names below are relative to this folder.
cd "$here"
A=algorithm_a.tal
R=refinement.tal
S=symmetry.tal
B=algorithm_b.tal
# Scenarios that also run on TLC.
T="$A:two_g0_none $A:two_g0_wf $A:two_g0_sf $A:two_g1_none $A:two_g1_wf $A:two_g2_none $A:two_g2_sf
$A:two_g5_wf $A:two_g5_sf $A:two_g1_nomemo $A:two_g5_rev $A:three_g0_wf_actall $A:three_s27_sf_actall
$A:three_s30_wf_actall $A:two_mf_ww $A:two_mf_ws $A:two_mf_sw $A:two_mf_sws
$R:ref2_wf $R:ref2_sf $R:ref2_wf_c1 $R:ref2_sf_c1 $R:ref2_wf_c2 $R:ref2_sf_c2 $R:ref2_sf_c12
$R:ref2_sf_fix1 $R:ref2_sf_c1_fix1 $R:ref2_sf_c2_fix1 $R:ref2_sf_c12_fix1
$S:sym4_none $S:sym4_fam_wf $S:sym4_fam_sf $S:sym4_dir_wf"
# Native only.
N="$A:three_s30_quiet $A:two_g1_sf $A:two_g2_wf $A:two_g3_none $A:two_g3_wf_dj $A:two_g3_sf_dj
$A:two_g2_nomemo $A:two_g3_nomemo $A:two_g2_rev $A:three_g0_none $A:three_g0_wf $A:three_g0_sf
$A:three_g1_none $A:three_s27_wf $A:three_s27_sf $A:three_s24_wf $A:three_s20_21_none
$A:three_s22_23_26_none $A:three_s30_none $A:three_s30_sf_actall $A:three_s33_none_actall
$A:three_s30_mi_wf_actall $A:three_s30_mi_sf_actall $A:two_mf_ws_g1 $A:two_mf_sw_g2
$A:three_mf_ws_part $A:three_mf_sw_part $A:three_mf_ss_s27_part
$R:ref3_wf $R:ref3_sf $R:ref3_sf_c1 $R:ref3_wf_c2 $R:ref3_sf_c2
$R:ref3_sf_fix1 $R:ref3_sf_c1_fix1 $R:ref3_sf_c2_fix1 $R:ref3_wf_c2_fix1
$S:sym4_fam_wf_rep2 $S:sym4_dir_sf_fam_wf $S:sym4_plain $S:sym5_fam_wf $S:sym5_fam_sf
$B:n2_tiny $B:n2_ws $B:n2_lt_w $B:n2_rec_until_s $B:n3_plain $B:n4_plain $B:n3_strong $B:n3_weak $B:n3_lt $B:n4_two_s $B:n4_two_lt $B:n2_unres $B:n2_unres_s $B:n3_unres"
# Mutations: each must be caught (exit 1).
M="$A:m1 $A:m2 $A:m3 $A:m4 $A:m5 $A:m5b $A:m6 $A:m6b $A:m6c $A:m7 $A:m8 $A:m9 $A:m9b $A:m10 $A:m11
$A:m13 $A:m14 $A:m15 $A:m16 $A:m17 $A:m17b $A:m18 $A:m18b $A:m19 $A:m19b $A:m20b $A:m21 $A:m21b
$A:m22b $A:m23 $A:m24 $A:m26 $A:m27
$R:rm30 $R:rm31 $R:rm32 $R:rm33 $R:rm34 $R:rm35 $R:rm36 $R:rm37
$S:sm40 $S:sm41 $S:sm42 $S:sm43 $S:sm44 $S:sm45 $S:sm45b $S:sm46 $S:sm46b
$B:m1 $B:m2 $B:m3 $B:m4_two_s $B:m4_two_lt $B:m5 $B:m6 $B:m7 $B:m8 $B:m9 $B:m10"
case "$mode" in
  tlc) list="$T"; engine=tlc ;;
  native) list="$T $N"; engine=native ;;
  mut) list="$M"; engine=native ;;
  *) echo "usage: run_checks.sh <native|tlc|mut> <out dir> [talia binary]"; exit 2 ;;
esac
for item in $list; do
  file=${item%%:*}
  s=${item#*:}
  (
    exec 7>"$out/.selfmodel.lock"
    flock 7
    t0=$(date +%s)
    timeout 600 $bin check "$file" --scenario "$s" --engine "$engine" --timeout 570 > "$out/$s.$mode" 2>&1
    echo "$file $s $mode exit=$? secs=$(( $(date +%s) - t0 )) $(grep -m1 'states' "$out/$s.$mode")" >> "$out/summary.txt"
  )
done
echo "$mode done" >> "$out/summary.txt"
