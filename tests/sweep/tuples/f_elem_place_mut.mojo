def add(mut xs: List[Int]) -> Int:
    xs[0] = 50
    return 1


def main():
    var xs: List[Int] = [7, 8]
    var t = (xs[0], add(xs), xs[0])
    print(t)
