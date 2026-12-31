import Catalogue.Properties.LargeReeGroupsWords

/-! The relation `(ab)^5 = 1` of the words for `{}^2F_4(q)`, checked on the basis vectors `e_{0}` to
`e_{12}` through the vectors `u_k = (ab)^{5-k} e_j` modulo `2`. -/

namespace Catalogue.Properties.LargeReeGroupsChain0

open Catalogue.Properties.ChevalleyRootElements Catalogue.Properties.ExceptionalAutomorphisms
  Catalogue.Properties.ChevalleyRootElementsChain Catalogue.SimpleGroupsData
  Catalogue.Properties.LargeReeGroupsWords

theorem s_0_0 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 0 [])
    ((vecs 0).getD 1 []) ((vecs 0).getD 0 []) = true := by decide +kernel

theorem s_0_1 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 1 [])
    ((vecs 0).getD 2 []) ((vecs 0).getD 1 []) = true := by decide +kernel

theorem s_0_2 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 2 [])
    ((vecs 0).getD 3 []) ((vecs 0).getD 2 []) = true := by decide +kernel

theorem s_0_3 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 3 [])
    ((vecs 0).getD 4 []) ((vecs 0).getD 3 []) = true := by decide +kernel

theorem s_0_4 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 4 [])
    ((vecs 0).getD 5 []) ((vecs 0).getD 4 []) = true := by decide +kernel

theorem s_1_0 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 0 [])
    ((vecs 1).getD 1 []) ((vecs 1).getD 0 []) = true := by decide +kernel

theorem s_1_1 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 1 [])
    ((vecs 1).getD 2 []) ((vecs 1).getD 1 []) = true := by decide +kernel

theorem s_1_2 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 2 [])
    ((vecs 1).getD 3 []) ((vecs 1).getD 2 []) = true := by decide +kernel

theorem s_1_3 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 3 [])
    ((vecs 1).getD 4 []) ((vecs 1).getD 3 []) = true := by decide +kernel

theorem s_1_4 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 4 [])
    ((vecs 1).getD 5 []) ((vecs 1).getD 4 []) = true := by decide +kernel

theorem s_2_0 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 0 [])
    ((vecs 2).getD 1 []) ((vecs 2).getD 0 []) = true := by decide +kernel

theorem s_2_1 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 1 [])
    ((vecs 2).getD 2 []) ((vecs 2).getD 1 []) = true := by decide +kernel

theorem s_2_2 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 2 [])
    ((vecs 2).getD 3 []) ((vecs 2).getD 2 []) = true := by decide +kernel

theorem s_2_3 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 3 [])
    ((vecs 2).getD 4 []) ((vecs 2).getD 3 []) = true := by decide +kernel

theorem s_2_4 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 4 [])
    ((vecs 2).getD 5 []) ((vecs 2).getD 4 []) = true := by decide +kernel

theorem s_3_0 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 0 [])
    ((vecs 3).getD 1 []) ((vecs 3).getD 0 []) = true := by decide +kernel

theorem s_3_1 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 1 [])
    ((vecs 3).getD 2 []) ((vecs 3).getD 1 []) = true := by decide +kernel

theorem s_3_2 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 2 [])
    ((vecs 3).getD 3 []) ((vecs 3).getD 2 []) = true := by decide +kernel

theorem s_3_3 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 3 [])
    ((vecs 3).getD 4 []) ((vecs 3).getD 3 []) = true := by decide +kernel

theorem s_3_4 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 4 [])
    ((vecs 3).getD 5 []) ((vecs 3).getD 4 []) = true := by decide +kernel

theorem s_4_0 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 0 [])
    ((vecs 4).getD 1 []) ((vecs 4).getD 0 []) = true := by decide +kernel

theorem s_4_1 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 1 [])
    ((vecs 4).getD 2 []) ((vecs 4).getD 1 []) = true := by decide +kernel

theorem s_4_2 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 2 [])
    ((vecs 4).getD 3 []) ((vecs 4).getD 2 []) = true := by decide +kernel

theorem s_4_3 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 3 [])
    ((vecs 4).getD 4 []) ((vecs 4).getD 3 []) = true := by decide +kernel

theorem s_4_4 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 4 [])
    ((vecs 4).getD 5 []) ((vecs 4).getD 4 []) = true := by decide +kernel

theorem s_5_0 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 0 [])
    ((vecs 5).getD 1 []) ((vecs 5).getD 0 []) = true := by decide +kernel

theorem s_5_1 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 1 [])
    ((vecs 5).getD 2 []) ((vecs 5).getD 1 []) = true := by decide +kernel

theorem s_5_2 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 2 [])
    ((vecs 5).getD 3 []) ((vecs 5).getD 2 []) = true := by decide +kernel

theorem s_5_3 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 3 [])
    ((vecs 5).getD 4 []) ((vecs 5).getD 3 []) = true := by decide +kernel

theorem s_5_4 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 4 [])
    ((vecs 5).getD 5 []) ((vecs 5).getD 4 []) = true := by decide +kernel

theorem s_6_0 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 0 [])
    ((vecs 6).getD 1 []) ((vecs 6).getD 0 []) = true := by decide +kernel

theorem s_6_1 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 1 [])
    ((vecs 6).getD 2 []) ((vecs 6).getD 1 []) = true := by decide +kernel

theorem s_6_2 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 2 [])
    ((vecs 6).getD 3 []) ((vecs 6).getD 2 []) = true := by decide +kernel

theorem s_6_3 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 3 [])
    ((vecs 6).getD 4 []) ((vecs 6).getD 3 []) = true := by decide +kernel

theorem s_6_4 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 4 [])
    ((vecs 6).getD 5 []) ((vecs 6).getD 4 []) = true := by decide +kernel

theorem s_7_0 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 0 [])
    ((vecs 7).getD 1 []) ((vecs 7).getD 0 []) = true := by decide +kernel

theorem s_7_1 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 1 [])
    ((vecs 7).getD 2 []) ((vecs 7).getD 1 []) = true := by decide +kernel

theorem s_7_2 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 2 [])
    ((vecs 7).getD 3 []) ((vecs 7).getD 2 []) = true := by decide +kernel

theorem s_7_3 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 3 [])
    ((vecs 7).getD 4 []) ((vecs 7).getD 3 []) = true := by decide +kernel

theorem s_7_4 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 4 [])
    ((vecs 7).getD 5 []) ((vecs 7).getD 4 []) = true := by decide +kernel

theorem s_8_0 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 0 [])
    ((vecs 8).getD 1 []) ((vecs 8).getD 0 []) = true := by decide +kernel

theorem s_8_1 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 1 [])
    ((vecs 8).getD 2 []) ((vecs 8).getD 1 []) = true := by decide +kernel

theorem s_8_2 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 2 [])
    ((vecs 8).getD 3 []) ((vecs 8).getD 2 []) = true := by decide +kernel

theorem s_8_3 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 3 [])
    ((vecs 8).getD 4 []) ((vecs 8).getD 3 []) = true := by decide +kernel

theorem s_8_4 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 4 [])
    ((vecs 8).getD 5 []) ((vecs 8).getD 4 []) = true := by decide +kernel

theorem s_9_0 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 0 [])
    ((vecs 9).getD 1 []) ((vecs 9).getD 0 []) = true := by decide +kernel

theorem s_9_1 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 1 [])
    ((vecs 9).getD 2 []) ((vecs 9).getD 1 []) = true := by decide +kernel

theorem s_9_2 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 2 [])
    ((vecs 9).getD 3 []) ((vecs 9).getD 2 []) = true := by decide +kernel

theorem s_9_3 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 3 [])
    ((vecs 9).getD 4 []) ((vecs 9).getD 3 []) = true := by decide +kernel

theorem s_9_4 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 4 [])
    ((vecs 9).getD 5 []) ((vecs 9).getD 4 []) = true := by decide +kernel

theorem s_10_0 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 0 [])
    ((vecs 10).getD 1 []) ((vecs 10).getD 0 []) = true := by decide +kernel

theorem s_10_1 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 1 [])
    ((vecs 10).getD 2 []) ((vecs 10).getD 1 []) = true := by decide +kernel

theorem s_10_2 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 2 [])
    ((vecs 10).getD 3 []) ((vecs 10).getD 2 []) = true := by decide +kernel

theorem s_10_3 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 3 [])
    ((vecs 10).getD 4 []) ((vecs 10).getD 3 []) = true := by decide +kernel

theorem s_10_4 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 4 [])
    ((vecs 10).getD 5 []) ((vecs 10).getD 4 []) = true := by decide +kernel

theorem s_11_0 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 0 [])
    ((vecs 11).getD 1 []) ((vecs 11).getD 0 []) = true := by decide +kernel

theorem s_11_1 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 1 [])
    ((vecs 11).getD 2 []) ((vecs 11).getD 1 []) = true := by decide +kernel

theorem s_11_2 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 2 [])
    ((vecs 11).getD 3 []) ((vecs 11).getD 2 []) = true := by decide +kernel

theorem s_11_3 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 3 [])
    ((vecs 11).getD 4 []) ((vecs 11).getD 3 []) = true := by decide +kernel

theorem s_11_4 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 4 [])
    ((vecs 11).getD 5 []) ((vecs 11).getD 4 []) = true := by decide +kernel

theorem s_12_0 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 0 [])
    ((vecs 12).getD 1 []) ((vecs 12).getD 0 []) = true := by decide +kernel

theorem s_12_1 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 1 [])
    ((vecs 12).getD 2 []) ((vecs 12).getD 1 []) = true := by decide +kernel

theorem s_12_2 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 2 [])
    ((vecs 12).getD 3 []) ((vecs 12).getD 2 []) = true := by decide +kernel

theorem s_12_3 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 3 [])
    ((vecs 12).getD 4 []) ((vecs 12).getD 3 []) = true := by decide +kernel

theorem s_12_4 : stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2 (segs.getD 4 [])
    ((vecs 12).getD 5 []) ((vecs 12).getD 4 []) = true := by decide +kernel

/-- Each segment `ab` maps `u_{k+1}` to `u_k` for the basis vectors `e_{0}` to `e_{12}`. -/
theorem chain : ∀ j < 13, ∀ k < segs.length, stepCheck F4.data.dim ChevalleyGroupsF4Tables.tabs 2
    (segs.getD k []) ((vecs (13 * 0 + j)).getD (k + 1) []) ((vecs (13 * 0 + j)).getD k []) = true := by
  intro j hj k hk
  have hk' : k < 5 := by simpa [segs] using hk
  match j, hj, k, hk' with
  | 0, _, 0, _ => exact s_0_0
  | 0, _, 1, _ => exact s_0_1
  | 0, _, 2, _ => exact s_0_2
  | 0, _, 3, _ => exact s_0_3
  | 0, _, 4, _ => exact s_0_4
  | 1, _, 0, _ => exact s_1_0
  | 1, _, 1, _ => exact s_1_1
  | 1, _, 2, _ => exact s_1_2
  | 1, _, 3, _ => exact s_1_3
  | 1, _, 4, _ => exact s_1_4
  | 2, _, 0, _ => exact s_2_0
  | 2, _, 1, _ => exact s_2_1
  | 2, _, 2, _ => exact s_2_2
  | 2, _, 3, _ => exact s_2_3
  | 2, _, 4, _ => exact s_2_4
  | 3, _, 0, _ => exact s_3_0
  | 3, _, 1, _ => exact s_3_1
  | 3, _, 2, _ => exact s_3_2
  | 3, _, 3, _ => exact s_3_3
  | 3, _, 4, _ => exact s_3_4
  | 4, _, 0, _ => exact s_4_0
  | 4, _, 1, _ => exact s_4_1
  | 4, _, 2, _ => exact s_4_2
  | 4, _, 3, _ => exact s_4_3
  | 4, _, 4, _ => exact s_4_4
  | 5, _, 0, _ => exact s_5_0
  | 5, _, 1, _ => exact s_5_1
  | 5, _, 2, _ => exact s_5_2
  | 5, _, 3, _ => exact s_5_3
  | 5, _, 4, _ => exact s_5_4
  | 6, _, 0, _ => exact s_6_0
  | 6, _, 1, _ => exact s_6_1
  | 6, _, 2, _ => exact s_6_2
  | 6, _, 3, _ => exact s_6_3
  | 6, _, 4, _ => exact s_6_4
  | 7, _, 0, _ => exact s_7_0
  | 7, _, 1, _ => exact s_7_1
  | 7, _, 2, _ => exact s_7_2
  | 7, _, 3, _ => exact s_7_3
  | 7, _, 4, _ => exact s_7_4
  | 8, _, 0, _ => exact s_8_0
  | 8, _, 1, _ => exact s_8_1
  | 8, _, 2, _ => exact s_8_2
  | 8, _, 3, _ => exact s_8_3
  | 8, _, 4, _ => exact s_8_4
  | 9, _, 0, _ => exact s_9_0
  | 9, _, 1, _ => exact s_9_1
  | 9, _, 2, _ => exact s_9_2
  | 9, _, 3, _ => exact s_9_3
  | 9, _, 4, _ => exact s_9_4
  | 10, _, 0, _ => exact s_10_0
  | 10, _, 1, _ => exact s_10_1
  | 10, _, 2, _ => exact s_10_2
  | 10, _, 3, _ => exact s_10_3
  | 10, _, 4, _ => exact s_10_4
  | 11, _, 0, _ => exact s_11_0
  | 11, _, 1, _ => exact s_11_1
  | 11, _, 2, _ => exact s_11_2
  | 11, _, 3, _ => exact s_11_3
  | 11, _, 4, _ => exact s_11_4
  | 12, _, 0, _ => exact s_12_0
  | 12, _, 1, _ => exact s_12_1
  | 12, _, 2, _ => exact s_12_2
  | 12, _, 3, _ => exact s_12_3
  | 12, _, 4, _ => exact s_12_4
  | j + 13, h, _, _ => exact absurd h (by omega)
  | _, _, k + 5, h => exact absurd h (by omega)

end Catalogue.Properties.LargeReeGroupsChain0
