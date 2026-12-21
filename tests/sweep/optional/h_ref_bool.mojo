def main():
    var o: Optional[Int] = 1
    ref r = o.value()
    if o:
        r = 7
    print(o)
