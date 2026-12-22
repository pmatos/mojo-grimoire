def main():
    var xs: List[Optional[Int]] = [1, None]
    xs[0].value() += 4
    print(xs[0].value(), xs[1])
