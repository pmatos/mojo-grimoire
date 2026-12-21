def main():
    var s = String("xyx")
    print(s.count(substr="x"), s.__contains__(substr="y"), s.startswith(prefix="x"))
    print(s.strip(chars="x"), s.lstrip(chars="x"), s.rstrip(chars="x"))
    print(s.ascii_rjust(fillchar=".", width=5), s.ascii_ljust(width=4), s.ascii_center(width=5))
    print(s.__add__(other="c"), s.__radd__(other="c"), s.__mul__(n=2))
    print(s.__eq__(rhs=s), s.__eq__(other="xyx"), s.__lt__(rhs="y"))
