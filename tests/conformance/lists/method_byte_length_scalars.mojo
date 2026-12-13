def main():
    var xs: List[Int] = [1, 2, 3]
    var flags: List[Bool] = [True, False, True]
    var none: List[Int] = []
    print(xs.byte_length(), flags.byte_length(), none.byte_length())
    var n = xs.byte_length()
    n += 1
    print(n, xs.byte_length() * 9223372036854775807)
    print(xs.byte_length() == 24, 24 < xs.byte_length())
    print(xs.byte_length() and 3, none.byte_length() or 5)
