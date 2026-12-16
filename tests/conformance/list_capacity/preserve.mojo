def main():
    var xs: List[Int] = [1, 2, 3]
    xs.reserve(7)
    xs[2] = 4
    xs.reverse()
    xs.swap_elements(0, 1)
    xs.unsafe_set(0, 9)
    print(xs, xs.capacity())
