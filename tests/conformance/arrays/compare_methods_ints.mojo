def main():
    var a = [1, 2]
    var b = [1, 3]
    print(a.__lt__(b), a.__le__(b), a.__gt__(b), a.__ge__(b), a.__eq__(b), a.__ne__(b))
    print(b.__lt__(a), b.__le__(a), b.__gt__(a), b.__ge__(a), b.__eq__(a), b.__ne__(a))
    print(a.__lt__([2, 0]), a.__lt__([1, 4]), a.__eq__([1, 2]), a.__ge__([0, 9]))
