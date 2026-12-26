import Borel

/-! Axioms of the main theorems and of the main steps of the proof, and checks that the main theorems prove their
statements. -/

universe u

#print axioms FinInv.Tree.ThmA.theoremA
#print axioms FinInv.Tree.CorB.corB_a
#print axioms FinInv.Tree.CorB.corB_b
#print axioms FinInv.Tree.CorB.corB_c
#print axioms FinInv.TreeL.treeL_paper
#print axioms FinInv.TreeL.treeL
#print axioms FinInv.TreeL.treeL_paper_ab
#print axioms FinInv.TreeL.treeL_ab
#print axioms FinInv.TreeL.treeL_a
#print axioms FinInv.Tree.tree_operator
#print axioms FinInv.Tree.Hyp.tree_hyp
#print axioms FinInv.Tree.not_borel
#print axioms FinInv.Tree.not_borel_coarser
#print axioms FinInv.Tree.hard
#print axioms FinInv.Tree.coarser
#print axioms FinInv.Tree.upper
#print axioms FinInv.Tree.Hyp.hyp_not_borel
#print axioms FinInv.Tree.Hyp.hyp_not_borel_coarser
#print axioms FinInv.Tree.Hyp.hyp_hard
#print axioms FinInv.Tree.Hyp.hyp_upper
#print axioms FinInv.Tree.branch_not_borel
#print axioms FinInv.Tree.branch_hard
#print axioms FinInv.Tree.exists_code
#print axioms FinInv.Tree.branch_red
#print axioms FinInv.Tree.continuous_red
#print axioms FinInv.Tree.exists_emb_step
#print axioms FinInv.Tree.exists_emb_start
#print axioms FinInv.Tree.exists_level_zero
#print axioms FinInv.Tree.exists_row
#print axioms FinInv.Tree.exists_emt_of
#print axioms FinInv.Tree.phi_congr
#print axioms FinInv.Tree.exists_tstep
#print axioms FinInv.Tree.sts_congr
#print axioms FinInv.Tree.norm_fT_sub_le
#print axioms FinInv.Tree.continuous_fT
#print axioms FinInv.Tree.spectrum_fT
#print axioms FinInv.Gen.sp_jl
#print axioms FinInv.Gen.mean_near
#print axioms FinInv.Gen.exists_not_far
#print axioms FinInv.Gen.exists_cluster
#print axioms FinInv.Tree.cm_born
#print axioms FinInv.Tree.sum_cm
#print axioms FinInv.Tree.cm_wait
#print axioms FinInv.Tree.wait_le
#print axioms FinInv.Tree.eq_zero_of_cluster
#print axioms FinInv.Tree.lat_of_not_branch
#print axioms FinInv.Tree.cauchy_qb
#print axioms FinInv.Tree.hasInv_of_branch
#print axioms FinInv.Tree.hasInv_iff
#print axioms FinInv.Tree.isClosed_col
#print axioms FinInv.Tree.image_inv3
#print axioms FinInv.Space.GenComm.exists_seq_poly
#print axioms FinInv.Space.GenComm.mem_polyWOT
#print axioms FinInv.Tree.Hyp.hyper_fT
#print axioms FinInv.Tree.Hyp.hasHyp_iff
#print axioms FinInv.Tree.Hyp.weak_op
#print axioms FinInv.Tree.Hyp.isClosed_gj
#print axioms FinInv.Tree.Hyp.image_hyp4
#print axioms FinInv.Tree.ThmA.exists_code_map
#print axioms FinInv.Tree.ThmA.reduce
#print axioms FinInv.Tree.ThmA.not_borel_wot
#print axioms FinInv.Tree.CorB.not_analytic
#print axioms FinInv.Tree.CorB.no_choice
#print axioms FinInv.Tree.CorB.hasInv_of_similar
#print axioms FinInv.Tree.CorB.analytic_sim
#print axioms FinInv.TreeL.forcing_tri
#print axioms FinInv.TreeL.bt_twin
#print axioms FinInv.TreeL.isQn_fL
#print axioms FinInv.TreeL.split_le
#print axioms FinInv.TreeL.infinite_dim_ST
#print axioms FinInv.TreeL.Hz_le_iff
#print axioms FinInv.TreeL.node_seq
#print axioms FinInv.TreeL.both_zero
#print axioms FinInv.TreeL.exists_prj
#print axioms FinInv.TreeL.closedEmbedding
#print axioms FinInv.TreeL.Comm.exists_seq
#print axioms FinInv.TreeL.partB
#print axioms FinInv.TreeL.near_level
#print axioms FinInv.TreeL.form_le
#print axioms FinInv.TreeL.comm_of_near
#print axioms FinInv.TreeL.commutes
#print axioms FinInv.TreeL.partC

example : FinInv.Tree.stmt_theoremA.{u} := FinInv.Tree.ThmA.theoremA
example : FinInv.Tree.stmt_corB_a := FinInv.Tree.CorB.corB_a
example : FinInv.Tree.stmt_corB_b := FinInv.Tree.CorB.corB_b
example : FinInv.Tree.stmt_corB_c := FinInv.Tree.CorB.corB_c
example : FinInv.TreeL.stmt_treeL_paper.{u} := FinInv.TreeL.treeL_paper
example : FinInv.TreeL.stmt_treeL.{u} := FinInv.TreeL.treeL
example : FinInv.TreeL.stmt_treeL_paper_ab.{u} := FinInv.TreeL.treeL_paper_ab
example : FinInv.TreeL.stmt_treeL_ab.{u} := FinInv.TreeL.treeL_ab
example : FinInv.TreeL.stmt_treeL_a.{u} := FinInv.TreeL.treeL_a
example : FinInv.Tree.stmt_tree := FinInv.Tree.tree_operator
example : FinInv.Tree.stmt_tree_hyp := FinInv.Tree.Hyp.tree_hyp
example : FinInv.Tree.stmt_borel := FinInv.Tree.not_borel
example : FinInv.Tree.stmt_borel_coarser := FinInv.Tree.not_borel_coarser
example : FinInv.Tree.stmt_hard := FinInv.Tree.hard
example : FinInv.Tree.stmt_coarser := FinInv.Tree.coarser
example : FinInv.Tree.stmt_upper := FinInv.Tree.upper
example : FinInv.Tree.stmt_hyp_borel := FinInv.Tree.Hyp.hyp_not_borel
example : FinInv.Tree.stmt_hyp_coarser := FinInv.Tree.Hyp.hyp_not_borel_coarser
example : FinInv.Tree.stmt_hyp_hard := FinInv.Tree.Hyp.hyp_hard
example : FinInv.Tree.stmt_hyp_upper := FinInv.Tree.Hyp.hyp_upper
example : FinInv.Tree.stmt_branch := FinInv.Tree.branch_not_borel
example : FinInv.Tree.stmt_branch_hard := FinInv.Tree.branch_hard
