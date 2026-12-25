"""Check the parametric certificates and regression counts."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import check


if __name__ == "__main__":
    out = StringIO()
    with redirect_stdout(out):
        check.main()
    print(out.getvalue(), end="")
    assert out.getvalue() == Path(__file__).with_name("expected.txt").read_text()
    print("All exact checks passed.")
