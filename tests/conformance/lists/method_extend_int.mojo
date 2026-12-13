def main():
    var xs: List[Int] = [1]
    xs.extend(7)
    xs.extend(xs[0])
    xs.extend(len(xs) + 2)
    print(len(xs), xs[1], xs[2], xs[3])
