def main():
    var xs: List[Bool] = [True]
    xs.extend([False, True])
    print(len(xs), xs[1], xs[2])
