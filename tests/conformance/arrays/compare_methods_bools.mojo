def main():
    var a = [False, True]
    var b = [True, False]
    print(a.__lt__(b), a.__le__(b), a.__gt__(b), a.__ge__(b), a.__eq__(b), a.__ne__(b))
    print(a.__lt__([False, False]), a.__gt__([False, True]), a.__eq__([False, True]))
    print(b.__ge__([True, False]), b.__ne__([True, True]))
