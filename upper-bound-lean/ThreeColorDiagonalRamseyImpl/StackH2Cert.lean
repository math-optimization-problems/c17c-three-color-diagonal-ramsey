module

public import ThreeColorDiagonalRamseyImpl.StackH2
import ThreeColorDiagonalRamseyImpl.StackH2Data0
import ThreeColorDiagonalRamseyImpl.StackH2Data1
import ThreeColorDiagonalRamseyImpl.StackH2Data2
import ThreeColorDiagonalRamseyImpl.StackH2Data3
import Mathlib.Tactic.IntervalCases

namespace ThreeColorDiagonalRamseyImpl

private theorem h2Bound_stage0 : H2Bound ((4000000 : ℝ) / DP) ((1201980 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 0) ?_ h2Stage0_hdr (by simp [h2Stage0_strips]) h2Stage0_cov
  intro k hk; simp [certifiedH2Lines] at hk

private theorem h2Bound_stage1 : H2Bound ((3800000 : ℝ) / DP) ((1209650 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 1) ?_ h2Stage1_hdr (by simp [h2Stage1_strips]) h2Stage1_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 1).length = 1 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0

private theorem h2Bound_stage2 : H2Bound ((3600000 : ℝ) / DP) ((1219290 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 2) ?_ h2Stage2_hdr (by simp [h2Stage2_strips]) h2Stage2_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 2).length = 2 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1

private theorem h2Bound_stage3 : H2Bound ((3400000 : ℝ) / DP) ((1231310 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 3) ?_ h2Stage3_hdr (by simp [h2Stage3_strips]) h2Stage3_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 3).length = 3 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2

private theorem h2Bound_stage4 : H2Bound ((3200000 : ℝ) / DP) ((1246160 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 4) ?_ h2Stage4_hdr (by simp [h2Stage4_strips]) h2Stage4_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 4).length = 4 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3

private theorem h2Bound_stage5 : H2Bound ((3100000 : ℝ) / DP) ((1254590 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 5) ?_ h2Stage5_hdr (by simp [h2Stage5_strips]) h2Stage5_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 5).length = 5 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4

private theorem h2Bound_stage6 : H2Bound ((3000000 : ℝ) / DP) ((1264090 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 6) ?_ h2Stage6_hdr (by simp [h2Stage6_strips]) h2Stage6_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 6).length = 6 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5

private theorem h2Bound_stage7 : H2Bound ((2900000 : ℝ) / DP) ((1274780 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 7) ?_ h2Stage7_hdr (by simp [h2Stage7_strips]) h2Stage7_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 7).length = 7 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6

private theorem h2Bound_stage8 : H2Bound ((2800000 : ℝ) / DP) ((1286750 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 8) ?_ h2Stage8_hdr (by simp [h2Stage8_strips]) h2Stage8_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 8).length = 8 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7

private theorem h2Bound_stage9 : H2Bound ((2700000 : ℝ) / DP) ((1300150 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 9) ?_ h2Stage9_hdr (by simp [h2Stage9_strips]) h2Stage9_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 9).length = 9 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7
  · exact h2Bound_stage8

private theorem h2Bound_stage10 : H2Bound ((2600000 : ℝ) / DP) ((1315160 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 10) ?_ h2Stage10_hdr (by simp [h2Stage10_strips]) h2Stage10_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 10).length = 10 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7
  · exact h2Bound_stage8
  · exact h2Bound_stage9

private theorem h2Bound_stage11 : H2Bound ((2550000 : ℝ) / DP) ((1323140 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 11) ?_ h2Stage11_hdr (by simp [h2Stage11_strips]) h2Stage11_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 11).length = 11 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7
  · exact h2Bound_stage8
  · exact h2Bound_stage9
  · exact h2Bound_stage10

private theorem h2Bound_stage12 : H2Bound ((2500000 : ℝ) / DP) ((1331600 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 12) ?_ h2Stage12_hdr (by simp [h2Stage12_strips]) h2Stage12_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 12).length = 12 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7
  · exact h2Bound_stage8
  · exact h2Bound_stage9
  · exact h2Bound_stage10
  · exact h2Bound_stage11

private theorem h2Bound_stage13 : H2Bound ((2450000 : ℝ) / DP) ((1340590 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 13) ?_ h2Stage13_hdr (by simp [h2Stage13_strips]) h2Stage13_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 13).length = 13 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7
  · exact h2Bound_stage8
  · exact h2Bound_stage9
  · exact h2Bound_stage10
  · exact h2Bound_stage11
  · exact h2Bound_stage12

private theorem h2Bound_stage14 : H2Bound ((2400000 : ℝ) / DP) ((1350160 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 14) ?_ h2Stage14_hdr (by simp [h2Stage14_strips]) h2Stage14_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 14).length = 14 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7
  · exact h2Bound_stage8
  · exact h2Bound_stage9
  · exact h2Bound_stage10
  · exact h2Bound_stage11
  · exact h2Bound_stage12
  · exact h2Bound_stage13

private theorem h2Bound_stage15 : H2Bound ((2350000 : ℝ) / DP) ((1360320 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 15) ?_ h2Stage15_hdr (by simp [h2Stage15_strips]) h2Stage15_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 15).length = 15 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7
  · exact h2Bound_stage8
  · exact h2Bound_stage9
  · exact h2Bound_stage10
  · exact h2Bound_stage11
  · exact h2Bound_stage12
  · exact h2Bound_stage13
  · exact h2Bound_stage14

private theorem h2Bound_stage16 : H2Bound ((2300000 : ℝ) / DP) ((1371120 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 16) ?_ h2Stage16_hdr (by simp [h2Stage16_strips]) h2Stage16_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 16).length = 16 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7
  · exact h2Bound_stage8
  · exact h2Bound_stage9
  · exact h2Bound_stage10
  · exact h2Bound_stage11
  · exact h2Bound_stage12
  · exact h2Bound_stage13
  · exact h2Bound_stage14
  · exact h2Bound_stage15

private theorem h2Bound_stage17 : H2Bound ((2250000 : ℝ) / DP) ((1382600 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 17) ?_ h2Stage17_hdr (by simp [h2Stage17_strips]) h2Stage17_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 17).length = 17 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7
  · exact h2Bound_stage8
  · exact h2Bound_stage9
  · exact h2Bound_stage10
  · exact h2Bound_stage11
  · exact h2Bound_stage12
  · exact h2Bound_stage13
  · exact h2Bound_stage14
  · exact h2Bound_stage15
  · exact h2Bound_stage16

private theorem h2Bound_stage18 : H2Bound ((2200000 : ℝ) / DP) ((1394810 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 18) ?_ h2Stage18_hdr (by simp [h2Stage18_strips]) h2Stage18_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 18).length = 18 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7
  · exact h2Bound_stage8
  · exact h2Bound_stage9
  · exact h2Bound_stage10
  · exact h2Bound_stage11
  · exact h2Bound_stage12
  · exact h2Bound_stage13
  · exact h2Bound_stage14
  · exact h2Bound_stage15
  · exact h2Bound_stage16
  · exact h2Bound_stage17

private theorem h2Bound_stage19 : H2Bound ((2150000 : ℝ) / DP) ((1407780 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 19) ?_ h2Stage19_hdr (by simp [h2Stage19_strips]) h2Stage19_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 19).length = 19 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7
  · exact h2Bound_stage8
  · exact h2Bound_stage9
  · exact h2Bound_stage10
  · exact h2Bound_stage11
  · exact h2Bound_stage12
  · exact h2Bound_stage13
  · exact h2Bound_stage14
  · exact h2Bound_stage15
  · exact h2Bound_stage16
  · exact h2Bound_stage17
  · exact h2Bound_stage18

private theorem h2Bound_stage20 : H2Bound ((2100000 : ℝ) / DP) ((1421600 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 20) ?_ h2Stage20_hdr (by simp [h2Stage20_strips]) h2Stage20_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 20).length = 20 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7
  · exact h2Bound_stage8
  · exact h2Bound_stage9
  · exact h2Bound_stage10
  · exact h2Bound_stage11
  · exact h2Bound_stage12
  · exact h2Bound_stage13
  · exact h2Bound_stage14
  · exact h2Bound_stage15
  · exact h2Bound_stage16
  · exact h2Bound_stage17
  · exact h2Bound_stage18
  · exact h2Bound_stage19

private theorem h2Bound_stage21 : H2Bound ((2050000 : ℝ) / DP) ((1436310 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 21) ?_ h2Stage21_hdr (by simp [h2Stage21_strips]) h2Stage21_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 21).length = 21 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7
  · exact h2Bound_stage8
  · exact h2Bound_stage9
  · exact h2Bound_stage10
  · exact h2Bound_stage11
  · exact h2Bound_stage12
  · exact h2Bound_stage13
  · exact h2Bound_stage14
  · exact h2Bound_stage15
  · exact h2Bound_stage16
  · exact h2Bound_stage17
  · exact h2Bound_stage18
  · exact h2Bound_stage19
  · exact h2Bound_stage20

private theorem h2Bound_stage22 : H2Bound ((2000000 : ℝ) / DP) ((1451980 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 22) ?_ h2Stage22_hdr (by simp [h2Stage22_strips]) h2Stage22_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 22).length = 22 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7
  · exact h2Bound_stage8
  · exact h2Bound_stage9
  · exact h2Bound_stage10
  · exact h2Bound_stage11
  · exact h2Bound_stage12
  · exact h2Bound_stage13
  · exact h2Bound_stage14
  · exact h2Bound_stage15
  · exact h2Bound_stage16
  · exact h2Bound_stage17
  · exact h2Bound_stage18
  · exact h2Bound_stage19
  · exact h2Bound_stage20
  · exact h2Bound_stage21

private theorem h2Bound_stage23 : H2Bound ((1950000 : ℝ) / DP) ((1468720 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 23) ?_ h2Stage23_hdr (by simp [h2Stage23_strips]) h2Stage23_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 23).length = 23 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7
  · exact h2Bound_stage8
  · exact h2Bound_stage9
  · exact h2Bound_stage10
  · exact h2Bound_stage11
  · exact h2Bound_stage12
  · exact h2Bound_stage13
  · exact h2Bound_stage14
  · exact h2Bound_stage15
  · exact h2Bound_stage16
  · exact h2Bound_stage17
  · exact h2Bound_stage18
  · exact h2Bound_stage19
  · exact h2Bound_stage20
  · exact h2Bound_stage21
  · exact h2Bound_stage22

private theorem h2Bound_stage24 : H2Bound ((1900000 : ℝ) / DP) ((1486560 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 24) ?_ h2Stage24_hdr (by simp [h2Stage24_strips]) h2Stage24_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 24).length = 24 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7
  · exact h2Bound_stage8
  · exact h2Bound_stage9
  · exact h2Bound_stage10
  · exact h2Bound_stage11
  · exact h2Bound_stage12
  · exact h2Bound_stage13
  · exact h2Bound_stage14
  · exact h2Bound_stage15
  · exact h2Bound_stage16
  · exact h2Bound_stage17
  · exact h2Bound_stage18
  · exact h2Bound_stage19
  · exact h2Bound_stage20
  · exact h2Bound_stage21
  · exact h2Bound_stage22
  · exact h2Bound_stage23

private theorem h2Bound_stage25 : H2Bound ((1850000 : ℝ) / DP) ((1505620 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 25) ?_ h2Stage25_hdr (by simp [h2Stage25_strips]) h2Stage25_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 25).length = 25 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7
  · exact h2Bound_stage8
  · exact h2Bound_stage9
  · exact h2Bound_stage10
  · exact h2Bound_stage11
  · exact h2Bound_stage12
  · exact h2Bound_stage13
  · exact h2Bound_stage14
  · exact h2Bound_stage15
  · exact h2Bound_stage16
  · exact h2Bound_stage17
  · exact h2Bound_stage18
  · exact h2Bound_stage19
  · exact h2Bound_stage20
  · exact h2Bound_stage21
  · exact h2Bound_stage22
  · exact h2Bound_stage23
  · exact h2Bound_stage24

private theorem h2Bound_stage26 : H2Bound ((1800000 : ℝ) / DP) ((1526290 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 26) ?_ h2Stage26_hdr (by simp [h2Stage26_strips]) h2Stage26_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 26).length = 26 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7
  · exact h2Bound_stage8
  · exact h2Bound_stage9
  · exact h2Bound_stage10
  · exact h2Bound_stage11
  · exact h2Bound_stage12
  · exact h2Bound_stage13
  · exact h2Bound_stage14
  · exact h2Bound_stage15
  · exact h2Bound_stage16
  · exact h2Bound_stage17
  · exact h2Bound_stage18
  · exact h2Bound_stage19
  · exact h2Bound_stage20
  · exact h2Bound_stage21
  · exact h2Bound_stage22
  · exact h2Bound_stage23
  · exact h2Bound_stage24
  · exact h2Bound_stage25

private theorem h2Bound_stage27 : H2Bound ((1750000 : ℝ) / DP) ((1548380 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 27) ?_ h2Stage27_hdr (by simp [h2Stage27_strips]) h2Stage27_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 27).length = 27 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7
  · exact h2Bound_stage8
  · exact h2Bound_stage9
  · exact h2Bound_stage10
  · exact h2Bound_stage11
  · exact h2Bound_stage12
  · exact h2Bound_stage13
  · exact h2Bound_stage14
  · exact h2Bound_stage15
  · exact h2Bound_stage16
  · exact h2Bound_stage17
  · exact h2Bound_stage18
  · exact h2Bound_stage19
  · exact h2Bound_stage20
  · exact h2Bound_stage21
  · exact h2Bound_stage22
  · exact h2Bound_stage23
  · exact h2Bound_stage24
  · exact h2Bound_stage25
  · exact h2Bound_stage26

private theorem h2Bound_stage28 : H2Bound ((1700000 : ℝ) / DP) ((1572570 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 28) ?_ h2Stage28_hdr (by simp [h2Stage28_strips]) h2Stage28_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 28).length = 28 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7
  · exact h2Bound_stage8
  · exact h2Bound_stage9
  · exact h2Bound_stage10
  · exact h2Bound_stage11
  · exact h2Bound_stage12
  · exact h2Bound_stage13
  · exact h2Bound_stage14
  · exact h2Bound_stage15
  · exact h2Bound_stage16
  · exact h2Bound_stage17
  · exact h2Bound_stage18
  · exact h2Bound_stage19
  · exact h2Bound_stage20
  · exact h2Bound_stage21
  · exact h2Bound_stage22
  · exact h2Bound_stage23
  · exact h2Bound_stage24
  · exact h2Bound_stage25
  · exact h2Bound_stage26
  · exact h2Bound_stage27

private theorem h2Bound_stage29 : H2Bound ((1650000 : ℝ) / DP) ((1596090 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 29) ?_ h2Stage29_hdr (by simp [h2Stage29_strips]) h2Stage29_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 29).length = 29 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7
  · exact h2Bound_stage8
  · exact h2Bound_stage9
  · exact h2Bound_stage10
  · exact h2Bound_stage11
  · exact h2Bound_stage12
  · exact h2Bound_stage13
  · exact h2Bound_stage14
  · exact h2Bound_stage15
  · exact h2Bound_stage16
  · exact h2Bound_stage17
  · exact h2Bound_stage18
  · exact h2Bound_stage19
  · exact h2Bound_stage20
  · exact h2Bound_stage21
  · exact h2Bound_stage22
  · exact h2Bound_stage23
  · exact h2Bound_stage24
  · exact h2Bound_stage25
  · exact h2Bound_stage26
  · exact h2Bound_stage27
  · exact h2Bound_stage28

private theorem h2Bound_stage30 : H2Bound ((1600000 : ℝ) / DP) ((1619320 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 30) ?_ h2Stage30_hdr (by simp [h2Stage30_strips]) h2Stage30_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 30).length = 30 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7
  · exact h2Bound_stage8
  · exact h2Bound_stage9
  · exact h2Bound_stage10
  · exact h2Bound_stage11
  · exact h2Bound_stage12
  · exact h2Bound_stage13
  · exact h2Bound_stage14
  · exact h2Bound_stage15
  · exact h2Bound_stage16
  · exact h2Bound_stage17
  · exact h2Bound_stage18
  · exact h2Bound_stage19
  · exact h2Bound_stage20
  · exact h2Bound_stage21
  · exact h2Bound_stage22
  · exact h2Bound_stage23
  · exact h2Bound_stage24
  · exact h2Bound_stage25
  · exact h2Bound_stage26
  · exact h2Bound_stage27
  · exact h2Bound_stage28
  · exact h2Bound_stage29

private theorem h2Bound_stage31 : H2Bound ((1500000 : ℝ) / DP) ((1665650 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 31) ?_ h2Stage31_hdr (by simp [h2Stage31_strips]) h2Stage31_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 31).length = 31 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7
  · exact h2Bound_stage8
  · exact h2Bound_stage9
  · exact h2Bound_stage10
  · exact h2Bound_stage11
  · exact h2Bound_stage12
  · exact h2Bound_stage13
  · exact h2Bound_stage14
  · exact h2Bound_stage15
  · exact h2Bound_stage16
  · exact h2Bound_stage17
  · exact h2Bound_stage18
  · exact h2Bound_stage19
  · exact h2Bound_stage20
  · exact h2Bound_stage21
  · exact h2Bound_stage22
  · exact h2Bound_stage23
  · exact h2Bound_stage24
  · exact h2Bound_stage25
  · exact h2Bound_stage26
  · exact h2Bound_stage27
  · exact h2Bound_stage28
  · exact h2Bound_stage29
  · exact h2Bound_stage30

private theorem h2Bound_stage32 : H2Bound ((1400000 : ℝ) / DP) ((1721120 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 32) ?_ h2Stage32_hdr (by simp [h2Stage32_strips]) h2Stage32_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 32).length = 32 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7
  · exact h2Bound_stage8
  · exact h2Bound_stage9
  · exact h2Bound_stage10
  · exact h2Bound_stage11
  · exact h2Bound_stage12
  · exact h2Bound_stage13
  · exact h2Bound_stage14
  · exact h2Bound_stage15
  · exact h2Bound_stage16
  · exact h2Bound_stage17
  · exact h2Bound_stage18
  · exact h2Bound_stage19
  · exact h2Bound_stage20
  · exact h2Bound_stage21
  · exact h2Bound_stage22
  · exact h2Bound_stage23
  · exact h2Bound_stage24
  · exact h2Bound_stage25
  · exact h2Bound_stage26
  · exact h2Bound_stage27
  · exact h2Bound_stage28
  · exact h2Bound_stage29
  · exact h2Bound_stage30
  · exact h2Bound_stage31

private theorem h2Bound_stage33 : H2Bound ((1300000 : ℝ) / DP) ((1786040 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 33) ?_ h2Stage33_hdr (by simp [h2Stage33_strips]) h2Stage33_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 33).length = 33 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7
  · exact h2Bound_stage8
  · exact h2Bound_stage9
  · exact h2Bound_stage10
  · exact h2Bound_stage11
  · exact h2Bound_stage12
  · exact h2Bound_stage13
  · exact h2Bound_stage14
  · exact h2Bound_stage15
  · exact h2Bound_stage16
  · exact h2Bound_stage17
  · exact h2Bound_stage18
  · exact h2Bound_stage19
  · exact h2Bound_stage20
  · exact h2Bound_stage21
  · exact h2Bound_stage22
  · exact h2Bound_stage23
  · exact h2Bound_stage24
  · exact h2Bound_stage25
  · exact h2Bound_stage26
  · exact h2Bound_stage27
  · exact h2Bound_stage28
  · exact h2Bound_stage29
  · exact h2Bound_stage30
  · exact h2Bound_stage31
  · exact h2Bound_stage32

private theorem h2Bound_stage34 : H2Bound ((1200000 : ℝ) / DP) ((1860000 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 34) ?_ h2Stage34_hdr (by simp [h2Stage34_strips]) h2Stage34_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 34).length = 34 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7
  · exact h2Bound_stage8
  · exact h2Bound_stage9
  · exact h2Bound_stage10
  · exact h2Bound_stage11
  · exact h2Bound_stage12
  · exact h2Bound_stage13
  · exact h2Bound_stage14
  · exact h2Bound_stage15
  · exact h2Bound_stage16
  · exact h2Bound_stage17
  · exact h2Bound_stage18
  · exact h2Bound_stage19
  · exact h2Bound_stage20
  · exact h2Bound_stage21
  · exact h2Bound_stage22
  · exact h2Bound_stage23
  · exact h2Bound_stage24
  · exact h2Bound_stage25
  · exact h2Bound_stage26
  · exact h2Bound_stage27
  · exact h2Bound_stage28
  · exact h2Bound_stage29
  · exact h2Bound_stage30
  · exact h2Bound_stage31
  · exact h2Bound_stage32
  · exact h2Bound_stage33

private theorem h2Bound_stage35 : H2Bound ((1100000 : ℝ) / DP) ((1953350 : ℝ) / DP) := by
  refine checkH2Stage_sound (lines := certifiedH2Lines.take 35) ?_ h2Stage35_hdr (by simp [h2Stage35_strips]) h2Stage35_cov
  intro k hk
  have hlen : (certifiedH2Lines.take 35).length = 35 := by decide
  rw [hlen] at hk
  interval_cases k
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7
  · exact h2Bound_stage8
  · exact h2Bound_stage9
  · exact h2Bound_stage10
  · exact h2Bound_stage11
  · exact h2Bound_stage12
  · exact h2Bound_stage13
  · exact h2Bound_stage14
  · exact h2Bound_stage15
  · exact h2Bound_stage16
  · exact h2Bound_stage17
  · exact h2Bound_stage18
  · exact h2Bound_stage19
  · exact h2Bound_stage20
  · exact h2Bound_stage21
  · exact h2Bound_stage22
  · exact h2Bound_stage23
  · exact h2Bound_stage24
  · exact h2Bound_stage25
  · exact h2Bound_stage26
  · exact h2Bound_stage27
  · exact h2Bound_stage28
  · exact h2Bound_stage29
  · exact h2Bound_stage30
  · exact h2Bound_stage31
  · exact h2Bound_stage32
  · exact h2Bound_stage33
  · exact h2Bound_stage34

public theorem certifiedH2Lines_sound :
    ∀ i (hi : i < certifiedH2Lines.length),
      H2Bound (((certifiedH2Lines[i]).1 : ℝ) / DP) (((certifiedH2Lines[i]).2 : ℝ) / DP) := by
  intro i hi
  have hlen : certifiedH2Lines.length = 36 := by decide
  rw [hlen] at hi
  interval_cases i
  · exact h2Bound_stage0
  · exact h2Bound_stage1
  · exact h2Bound_stage2
  · exact h2Bound_stage3
  · exact h2Bound_stage4
  · exact h2Bound_stage5
  · exact h2Bound_stage6
  · exact h2Bound_stage7
  · exact h2Bound_stage8
  · exact h2Bound_stage9
  · exact h2Bound_stage10
  · exact h2Bound_stage11
  · exact h2Bound_stage12
  · exact h2Bound_stage13
  · exact h2Bound_stage14
  · exact h2Bound_stage15
  · exact h2Bound_stage16
  · exact h2Bound_stage17
  · exact h2Bound_stage18
  · exact h2Bound_stage19
  · exact h2Bound_stage20
  · exact h2Bound_stage21
  · exact h2Bound_stage22
  · exact h2Bound_stage23
  · exact h2Bound_stage24
  · exact h2Bound_stage25
  · exact h2Bound_stage26
  · exact h2Bound_stage27
  · exact h2Bound_stage28
  · exact h2Bound_stage29
  · exact h2Bound_stage30
  · exact h2Bound_stage31
  · exact h2Bound_stage32
  · exact h2Bound_stage33
  · exact h2Bound_stage34
  · exact h2Bound_stage35

end ThreeColorDiagonalRamseyImpl
