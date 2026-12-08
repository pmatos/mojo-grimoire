def main():
    var a = [[1], [2]]
    var b = [[1], [3]]
    print(a.__lt__(b), a.__le__(b), a.__gt__(b), a.__ge__(b), a.__eq__(b), a.__ne__(b))
    print(a.__eq__([[1], [2]]), a.__ne__([[1], [9]]), a.__lt__([[0], [9]]))
    var c = [[True], [False]]
    var d = [[True], [True]]
    print(c.__lt__(d), c.__gt__(d), c.__eq__(d))
