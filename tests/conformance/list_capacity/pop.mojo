def main():
    var xs: List[Int] = [1, 2, 3]
    xs.reserve(8)
    xs.shrink(2)
    print(xs.capacity())
    print(xs.pop(), xs.capacity())
    xs.reverse()
    print(xs.capacity())
