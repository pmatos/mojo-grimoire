def f(var a: List[Int]) -> ref [a] List[Int]:
    return a


def main():
    var xs: List[Int] = [1, 2]
    ref r = f(xs^)
    xs = [7]
    r.append(4)
    print(len(xs))
