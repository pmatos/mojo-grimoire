def set(mut i: Int):
    i = 9

def set_return(mut i: Int) -> Int:
    i = 1
    return 0

def make() -> Array[Int, 2]:
    return [3, 4]

def swap(mut i: Int, mut j: Int):
    var t = i
    i = j
    j = t

def main():
    var a = [1, 2]
    ref r = a^.__getitem__(0)
    r = 9
    print(a[0])
