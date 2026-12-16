def main():
    var xs: List[Int] = [1, 2, 3]
    xs.reserve(9)
    var ys: List[List[Int]] = [xs^]
    ys.reserve(5)
    ys[0].append(4)
    var zs = ys.copy()
    print(zs.capacity(), zs[0].capacity(), zs)
