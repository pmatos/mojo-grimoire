def bad(n: Int) raises -> Int:
    print("bad", n)
    if n > 0:
        raise Error("no")
    return n


def main():
    var xs: List[Int] = [1, 2]
    var r = Pointer(to=xs[0])
    try:
        xs.append(bad(1))
    except:
        print(r[])
