def f(var a: List[Int]) -> ref [a] List[Int]:
    return a


def main():
    var xs: List[Int] = [1, 2]
    var n = len(f(xs^))
    print(n)
