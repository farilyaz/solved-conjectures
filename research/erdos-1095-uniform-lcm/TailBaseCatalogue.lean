import TailBaseList

namespace ErdosSelfridgeInterval.Tail

set_option maxRecDepth 131072
set_option maxHeartbeats 0

private theorem checkPages_append {start mid stop : Nat} {left right : List BasePage}
    (hl : checkPages mid start left = true) (hr : checkPages stop mid right = true) :
    checkPages stop start (left ++ right) = true := by
  induction left generalizing start with
  | nil =>
    have h : start = mid := by simpa [checkPages] using hl
    simpa [h] using hr
  | cons page rest ih =>
    simp only [List.cons_append, checkPages, Bool.and_eq_true] at hl ⊢
    exact ⟨hl.1, ih hl.2⟩

private noncomputable def pages2 : List BasePage := readBasePages 2 to 4098 inPagesOf 1024

private theorem pages2_checked : checkPages 4098 2 pages2 = true := by
  decide +kernel

private noncomputable def pages4098 : List BasePage := readBasePages 4098 to 8194 inPagesOf 1024

private theorem pages4098_checked : checkPages 8194 4098 pages4098 = true := by
  decide +kernel

private noncomputable def pages8194 : List BasePage := readBasePages 8194 to 12290 inPagesOf 1024

private theorem pages8194_checked : checkPages 12290 8194 pages8194 = true := by
  decide +kernel

private noncomputable def pages12290 : List BasePage := readBasePages 12290 to 16386 inPagesOf 1024

private theorem pages12290_checked : checkPages 16386 12290 pages12290 = true := by
  decide +kernel

private noncomputable def pages16386 : List BasePage := readBasePages 16386 to 20482 inPagesOf 1024

private theorem pages16386_checked : checkPages 20482 16386 pages16386 = true := by
  decide +kernel

private noncomputable def pages20482 : List BasePage := readBasePages 20482 to 24578 inPagesOf 1024

private theorem pages20482_checked : checkPages 24578 20482 pages20482 = true := by
  decide +kernel

private noncomputable def pages24578 : List BasePage := readBasePages 24578 to 28674 inPagesOf 1024

private theorem pages24578_checked : checkPages 28674 24578 pages24578 = true := by
  decide +kernel

private noncomputable def pages28674 : List BasePage := readBasePages 28674 to 32770 inPagesOf 1024

private theorem pages28674_checked : checkPages 32770 28674 pages28674 = true := by
  decide +kernel

private noncomputable def pages32770 : List BasePage := readBasePages 32770 to 36866 inPagesOf 1024

private theorem pages32770_checked : checkPages 36866 32770 pages32770 = true := by
  decide +kernel

private noncomputable def pages36866 : List BasePage := readBasePages 36866 to 40962 inPagesOf 1024

private theorem pages36866_checked : checkPages 40962 36866 pages36866 = true := by
  decide +kernel

private noncomputable def pages40962 : List BasePage := readBasePages 40962 to 45058 inPagesOf 1024

private theorem pages40962_checked : checkPages 45058 40962 pages40962 = true := by
  decide +kernel

private noncomputable def pages45058 : List BasePage := readBasePages 45058 to 49154 inPagesOf 1024

private theorem pages45058_checked : checkPages 49154 45058 pages45058 = true := by
  decide +kernel

private noncomputable def pages49154 : List BasePage := readBasePages 49154 to 53250 inPagesOf 1024

private theorem pages49154_checked : checkPages 53250 49154 pages49154 = true := by
  decide +kernel

private noncomputable def pages53250 : List BasePage := readBasePages 53250 to 57346 inPagesOf 1024

private theorem pages53250_checked : checkPages 57346 53250 pages53250 = true := by
  decide +kernel

private noncomputable def pages57346 : List BasePage := readBasePages 57346 to 61442 inPagesOf 1024

private theorem pages57346_checked : checkPages 61442 57346 pages57346 = true := by
  decide +kernel

private noncomputable def pages61442 : List BasePage := readBasePages 61442 to 65538 inPagesOf 1024

private theorem pages61442_checked : checkPages 65538 61442 pages61442 = true := by
  decide +kernel

private noncomputable def pages65538 : List BasePage := readBasePages 65538 to 69634 inPagesOf 1024

private theorem pages65538_checked : checkPages 69634 65538 pages65538 = true := by
  decide +kernel

private noncomputable def pages69634 : List BasePage := readBasePages 69634 to 73730 inPagesOf 1024

private theorem pages69634_checked : checkPages 73730 69634 pages69634 = true := by
  decide +kernel

private noncomputable def pages73730 : List BasePage := readBasePages 73730 to 77826 inPagesOf 1024

private theorem pages73730_checked : checkPages 77826 73730 pages73730 = true := by
  decide +kernel

private noncomputable def pages77826 : List BasePage := readBasePages 77826 to 81922 inPagesOf 1024

private theorem pages77826_checked : checkPages 81922 77826 pages77826 = true := by
  decide +kernel

private noncomputable def pages81922 : List BasePage := readBasePages 81922 to 86018 inPagesOf 1024

private theorem pages81922_checked : checkPages 86018 81922 pages81922 = true := by
  decide +kernel

private noncomputable def pages86018 : List BasePage := readBasePages 86018 to 90114 inPagesOf 1024

private theorem pages86018_checked : checkPages 90114 86018 pages86018 = true := by
  decide +kernel

private noncomputable def pages90114 : List BasePage := readBasePages 90114 to 94210 inPagesOf 1024

private theorem pages90114_checked : checkPages 94210 90114 pages90114 = true := by
  decide +kernel

private noncomputable def pages94210 : List BasePage := readBasePages 94210 to 98306 inPagesOf 1024

private theorem pages94210_checked : checkPages 98306 94210 pages94210 = true := by
  decide +kernel

private noncomputable def pages98306 : List BasePage := readBasePages 98306 to 100001 inPagesOf 1024

private theorem pages98306_checked : checkPages 100001 98306 pages98306 = true := by
  decide +kernel

noncomputable def tailPages : List BasePage :=
  pages2 ++
  pages4098 ++
  pages8194 ++
  pages12290 ++
  pages16386 ++
  pages20482 ++
  pages24578 ++
  pages28674 ++
  pages32770 ++
  pages36866 ++
  pages40962 ++
  pages45058 ++
  pages49154 ++
  pages53250 ++
  pages57346 ++
  pages61442 ++
  pages65538 ++
  pages69634 ++
  pages73730 ++
  pages77826 ++
  pages81922 ++
  pages86018 ++
  pages90114 ++
  pages94210 ++
  pages98306

theorem tailPages_checked : checkPages 100001 2 tailPages = true := by
  unfold tailPages
  have checked4098 := pages2_checked
  have checked8194 := checkPages_append checked4098 pages4098_checked
  have checked12290 := checkPages_append checked8194 pages8194_checked
  have checked16386 := checkPages_append checked12290 pages12290_checked
  have checked20482 := checkPages_append checked16386 pages16386_checked
  have checked24578 := checkPages_append checked20482 pages20482_checked
  have checked28674 := checkPages_append checked24578 pages24578_checked
  have checked32770 := checkPages_append checked28674 pages28674_checked
  have checked36866 := checkPages_append checked32770 pages32770_checked
  have checked40962 := checkPages_append checked36866 pages36866_checked
  have checked45058 := checkPages_append checked40962 pages40962_checked
  have checked49154 := checkPages_append checked45058 pages45058_checked
  have checked53250 := checkPages_append checked49154 pages49154_checked
  have checked57346 := checkPages_append checked53250 pages53250_checked
  have checked61442 := checkPages_append checked57346 pages57346_checked
  have checked65538 := checkPages_append checked61442 pages61442_checked
  have checked69634 := checkPages_append checked65538 pages65538_checked
  have checked73730 := checkPages_append checked69634 pages69634_checked
  have checked77826 := checkPages_append checked73730 pages73730_checked
  have checked81922 := checkPages_append checked77826 pages77826_checked
  have checked86018 := checkPages_append checked81922 pages81922_checked
  have checked90114 := checkPages_append checked86018 pages86018_checked
  have checked94210 := checkPages_append checked90114 pages90114_checked
  have checked98306 := checkPages_append checked94210 pages94210_checked
  have checked100001 := checkPages_append checked98306 pages98306_checked
  exact checked100001

theorem tailBases_eq : tailBases = candidateBases tailPages := by
  decide +kernel

end ErdosSelfridgeInterval.Tail
