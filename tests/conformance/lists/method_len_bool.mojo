def show(xs: List[Int]):
    print(xs.__len__(), xs.__bool__())

def main():
    var xs: List[Int] = [1, 2, 3]
    show(xs)
    while xs.__bool__():
        print(xs.pop(), xs.__len__())
    show(xs)
    print(xs.__len__() - 1)
