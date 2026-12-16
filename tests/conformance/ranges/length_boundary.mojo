def main() raises:
    var r = range(-1, 9223372036854775807)
    var use_length = False
    print(use_length and len(r) == 1, (not use_length) or r.__len__() == 2)
    print(next(r))
    print(len(r), r.__len__())
