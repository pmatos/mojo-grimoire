def main():
    var xs: List[Int] = [1, 2, 3]
    ref r = xs[0]
    var i = 0
    while i < 3:
        i += 1
        print(r)
        if i == 1:
            xs.append(4)
            continue
    print(len(xs))
