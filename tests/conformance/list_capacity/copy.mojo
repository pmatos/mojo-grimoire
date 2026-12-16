def main():
    var xs: List[Int] = [1, 2, 3]
    xs.reserve(12)
    var ys = xs.copy()
    print(ys.capacity())
    var zs = List[Int](xs)
    print(zs.capacity(), xs.capacity())
