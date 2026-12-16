def main():
    var xs: List[Int] = [1, 2, 3]
    xs.reserve(8)
    var a = xs[::2]
    print(a.capacity(), a)
    var b = xs[::-1]
    print(b.capacity())
