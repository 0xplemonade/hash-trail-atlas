"""Regression cases for the standalone Lean verification step."""
import json
from pathlib import Path
import re
import tempfile
import unittest

from verify_lean import ROOT, inventory, check_messages, check_plain_messages, verify_corpus

SOURCE = """namespace Example
theorem ok' (x : Nat) : x = x := rfl
#print axioms ok'
theorem extensionality : (True ∧ True) = True := by
  apply propext
  exact ⟨fun _ => trivial, fun _ => ⟨trivial, trivial⟩⟩
end Example
#print axioms Example.extensionality
"""
REPORTS = {3: "Example.ok'", 8: "Example.extensionality"}


def message(row, body, severity="information"):
    return json.dumps({"severity": severity, "pos": {"line": row}, "data": body})


FIRST = message(3, "'Example.ok'' does not depend on any axioms")
SECOND = message(8, "'Example.extensionality' depends on axioms: [propext]")


class TestVerification(unittest.TestCase):
    def test_scoped_names_and_apostrophe(self):
        self.assertEqual(inventory(SOURCE), REPORTS)
        check_messages([FIRST, SECOND], REPORTS)

    def test_comments_preserve_positions(self):
        self.assertEqual(inventory("/- sorry /- admit -/ -/ " + SOURCE + "-- axiom\n"), REPORTS)

    def test_missing_or_repeated_audit(self):
        for replacement in ["", "#print axioms ok'"]:
            with self.assertRaises(ValueError):
                inventory(SOURCE.replace("#print axioms Example.extensionality", replacement))

    def test_unrecognized_declaration_cannot_disappear(self):
        with self.assertRaises(ValueError):
            inventory(SOURCE.replace("end Example", "@[simp] theorem extra : True := trivial\nend Example"))

    def test_hidden_placeholder(self):
        for text in ["by exact sorry", "by\n  native_decide", "by\n  bv_decide", "by admit"]:
            with self.assertRaises(ValueError):
                inventory(SOURCE.replace("rfl", text))

    def test_incomplete_or_duplicate_reports(self):
        for reports in [[], [FIRST], [FIRST, FIRST], [SECOND, FIRST, SECOND]]:
            with self.assertRaises(ValueError):
                check_messages(reports, REPORTS)

    def test_unexpected_report(self):
        with self.assertRaises(ValueError):
            check_messages([FIRST, SECOND.replace("extensionality", "unrelated")], REPORTS)
        with self.assertRaises(ValueError):
            check_messages([FIRST, message(6, "'Example.extensionality' depends on axioms: [propext]")], REPORTS)

    def test_axiom_allowlist(self):
        for name in ["untrusted", "sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"]:
            with self.assertRaises(ValueError):
                check_messages([FIRST, SECOND.replace("propext", "propext, " + name)], REPORTS)

    def test_diagnostics(self):
        for event in [message(4, "failed", "error"), message(4, "declaration uses 'sorry'", "warning")]:
            with self.assertRaises(ValueError):
                check_messages([FIRST, SECOND, event], REPORTS)

    def test_missing_directory_is_a_failure(self):
        with tempfile.TemporaryDirectory() as root:
            with self.assertRaises(ValueError):
                verify_corpus(Path(root), None)

    def test_named_section_and_dotted_decl_inside_namespace(self):
        src = (
            "namespace Example\n"
            "section helpers\n"
            "theorem Foo.ok (x : Nat) : x = x := rfl\n"
            "end helpers\n"
            "#print axioms Foo.ok\n"
            "end Example\n"
        )
        self.assertEqual(inventory(src), {5: "Example.Foo.ok"})
        with self.assertRaises(ValueError):
            inventory(src.replace("end helpers", "end wrong"))

    def test_counts_in_plan(self):
        plan = ROOT / "sha256/r39_b31_k31_naf5/SUB80_FAMILIES_AND_PLAN.md"
        entries = re.findall(r"\]\(([^)]+\.lean)\) — (\d+) theorems", plan.read_text(encoding="utf-8"))
        self.assertTrue(entries)
        for link, count in entries:
            with self.subTest(link=link):
                source = (plan.parent / link).read_text(encoding="utf-8")
                self.assertEqual(len(inventory(source)), int(count))

    def test_plain_messages_strict_order_and_allowlist(self):
        p1 = "'Example.ok'' does not depend on any axioms"
        p2 = "'Example.extensionality' depends on axioms: [propext]"
        check_plain_messages([p1, p2], REPORTS)
        # Wrapped multi-line axiom list (when long theorem names exceed Lean's 80-col pretty-printer)
        check_plain_messages([p1, "'Example.extensionality' depends on axioms: [propext,", "  Quot.sound]"], REPORTS)
        for bad in [[], [p1], [p2, p1], [p1, p2, p2], [p1, "unrelated noise", p2], [p1, "'Example.extensionality' depends on axioms: [propext,"]]:
            with self.assertRaises(ValueError):
                check_plain_messages(bad, REPORTS)
        with self.assertRaises(ValueError):
            check_plain_messages([p1, p2.replace("propext", "propext, sorryAx")], REPORTS)
        with self.assertRaises(ValueError):
            check_plain_messages([p1, p2], REPORTS, stderr="warning: declaration uses 'sorry'")
