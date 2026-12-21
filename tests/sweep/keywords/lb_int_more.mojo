def main():
    var n = 5
    var b = True
    print(n.__sub__(rhs=1), n.__mul__(rhs=2), n.__floordiv__(rhs=2), n.__mod__(rhs=2))
    print(n.__rsub__(value=1), n.__rpow__(base=2), n.__eq__(rhs=5), n.__lt__(rhs=5))
    print(n.__and__(rhs=1), n.__lshift__(rhs=1))
    print(b.__and__(rhs=False), b.__or__(rhs=False), b.__eq__(rhs=False))
