def main():
    var xs: List[Int] = []
    xs._unchecked_grow(3, 4)
    print(xs, xs._len, xs.capacity())
