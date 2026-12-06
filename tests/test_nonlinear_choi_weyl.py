"""Pytest suite for Cycle #37: Nonlinear Choi-Jamiolkowski Duality,
Projective Unitary d-Designs, and Exponential Growth of the k-Positivity Threshold."""

import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "scripts"))
import verify_nonlinear_choi_weyl as v


def test_zero_float_ast_audit():
    res = v.audit_zero_float_ast(pathlib.Path(v.__file__))
    assert res["status"] == "ZERO_FLOAT_AST_CLEAN"
    assert res["violations"] == 0


def test_theorem_2_3_projective_designs_and_isolation():
    res = v.verify_theorem_2_3_projective_designs()
    assert res["A4_2design_exact"] is True
    assert res["A4_fails_3design"] is True
    assert res["S4_3design_exact"] is True
    assert res["S4_fails_4design"] is True
    assert res["A5_5design_mults_j0_to_j6"] == [1, 0, 0, 0, 0, 0, 1]
    assert res["noncovariant_PeterWeyl_A4_isolation"] == "EXACT_MATCH"


def test_theorem_2_6_schur_multiplied_quadratic():
    res = v.verify_theorem_2_6_schur_multiplied()
    assert res["n=2"]["exact_factorization"] is True
    assert res["n=3"]["exact_factorization"] is True
    assert res["indefinite_n3_witness_min_eig_M"] == "-1/2"
    assert res["indefinite_n3_witness_min_eig_2x2_principal"] == "1/4"
    assert res["x2_I3_min_eig_CW"] == "-1/2"


def test_theorem_3_2_heisenberg_weyl_saturation():
    res = v.verify_theorem_3_2_heisenberg_weyl()
    for n in (2, 3, 4, 5):
        assert res[f"n={n}"]["exact"] is True
        assert res[f"n={n}"]["basis_size"] == n * n


def test_theorem_4_1_box_duality_exponential():
    res = v.verify_theorem_4_1_box_duality_dimensions()
    assert len(res["diagonal_n2_to_n8"]) == 7
    assert res["diagonal_n2_to_n8"][0]["K_NL_lb"] == 3
    assert res["diagonal_n2_to_n8"][-1]["K_NL_lb"] == 6435


def test_theorem_5_1_curvature_norm_and_a4_saturation():
    res = v.verify_theorem_5_1_curvature_and_a4_saturation()
    assert res["R=2"]["isotropic_ratio"] == "1/3"
    assert res["R=3"]["isotropic_ratio"] == "4/9"
    assert res["R=2"]["generic_complex_identity_exact"] is True
    assert res["R=3"]["generic_complex_identity_exact"] is True
    assert "0" in res["A4_saturation_k12_eigs"]
