from std.builtin.builtin_slice import ContiguousSlice, StridedSlice


def main():
    var xs: List[Int] = [1, 2, 3]
    var a: Bool = xs[ContiguousSlice(0, 2, None)]
