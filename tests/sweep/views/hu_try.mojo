def g() raises:
    raise Error("no")

def main():
    var xs: List[Int] = [1, 2, 3]
    var a = xs[0:]
    try:
        xs.append(1)
        g()
    except e:
        print(a)
