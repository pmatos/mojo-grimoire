def f(var a: List[Int]) -> ref [a] List[Int]:
    return a^


def main():
    var xs: List[Int] = [1, 2, 3]
    ref r = f(xs^)
    xs = [4, 5]
    print(len(r))
