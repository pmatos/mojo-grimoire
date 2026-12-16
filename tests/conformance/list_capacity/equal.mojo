def main():
    var xs: List[Int] = [1, 2, 3]
    var ys = xs.copy()
    xs.reserve(14)
    print(xs == ys, xs.capacity(), ys.capacity())
