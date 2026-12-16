def main():
    var xs: List[Int] = []
    xs._grow_amortized(1)
    print(xs, xs._len, xs.capacity())
