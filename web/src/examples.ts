// The test suite checks these files too.
import max from "../../tests/horn/examples/max.smt2?raw";
import range from "../../tests/horn/examples/range.smt2?raw";
import sum from "../../tests/horn/examples/sum.smt2?raw";
import withdraw from "../../tests/horn/examples/withdraw.smt2?raw";

/** The tasks that the page offers to load. The first is shown on the first visit. */
export const EXAMPLES = [
  { name: "Maximum (safe)", source: withoutDirective(max) },
  { name: "Overdraft (unsafe)", source: withoutDirective(withdraw) },
  { name: "Recursive sum, with a kvar", source: withoutDirective(sum) },
  { name: "Growing range, with a datatype", source: withoutDirective(range) },
] as const;

/** Removes the first line, `;@ outcome`, which is for the test suite. */
function withoutDirective(source: string): string {
  return source.replace(/^;@.*\n/, "");
}
