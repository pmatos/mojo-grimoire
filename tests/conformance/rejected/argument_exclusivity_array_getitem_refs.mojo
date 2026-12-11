def swap(mut x: Int, mut y: Int):
    var t = x
    x = y
    y = t
def main():
    var a = [1, 2]
    swap(a.__getitem__(0), a.__getitem__(1))
    print(a[0], a[1])
