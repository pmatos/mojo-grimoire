def main():
    var xs: List[Int] = [1, 2, 3]
    var ys: List[Int] = [4, 5]
    ys.reserve(31)
    xs.extend(ys^)
    print(xs, xs.capacity())
