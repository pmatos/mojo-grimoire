def bump(mut x: Int):
    x += 10

def main():
    var xs: List[Int] = [1, 2, 3]
    var i = 1
    print(xs.__getitem__(i), xs.__getitem__(i - 1) + xs.__len__())
    ref r = xs.__getitem__(2)
    r = 5
    bump(xs.__getitem__(0))
    print(xs[0], xs[2])
    var ls: List[List[Int]] = [[1], [2, 3]]
    print(len(ls.__getitem__(1)), ls.count(ls.__getitem__(0)))
