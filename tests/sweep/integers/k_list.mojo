def main():
    var xs: List[Int8] = [1, 2, 127]
    xs[2] += 1
    xs.append(5)
    xs[0] = xs[1] * 100
    print(xs, len(xs), xs[2])
