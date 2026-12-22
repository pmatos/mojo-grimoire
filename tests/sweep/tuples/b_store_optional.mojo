def main():
    var t: Tuple[Int, Optional[Int]] = (4, None)
    t[1] = 3
    print(t)
    t[1] = None
    print(t)
