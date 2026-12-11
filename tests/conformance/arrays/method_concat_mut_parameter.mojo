def f(mut a: Array[Int, 2]):
    var c = a^.concat([3])
    print(len(c))
    a = [5, 6]
def main():
    var a = [1, 2]
    f(a)
    print(a[0])
