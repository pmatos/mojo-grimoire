def main() raises:
    var xs: List[Int] = [1, 2, 3]
    print(xs.index(2), xs.index(2, 1, 3))
    try:
        print(xs.index(5))
    except e:
        print("caught", e)
