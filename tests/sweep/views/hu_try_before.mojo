def g() raises:
    raise Error("no")

def main():
    var xs: List[Int] = [1, 2, 3]
    var a = xs[0:]
    try:
        g()
        xs.append(1)
    except e:
        print(a)
