def main():
    var xs: List[Int] = [1, 2]
    xs.reserve(capacity=20)
    xs.shrink(new_length=1)
    print(xs)
