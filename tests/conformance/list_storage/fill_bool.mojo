def main():
    var xs: List[Bool] = [True]
    xs._unchecked_grow(3, False)
    print(xs, xs._len, xs.capacity())
