def main():
    var xs: List[Bool] = [True, False]
    xs.resize(3, xs[0])
    print(len(xs), xs[2])
