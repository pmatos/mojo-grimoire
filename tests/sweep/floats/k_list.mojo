def main():
    var xs: List[Float64] = [1, 2.5, -0.0]
    xs.append(0.1)
    xs[0] += 0.2
    print(xs, len(xs))
    var ys: List[Float32] = [0.1, 1e-45]
    print(ys)
