## A refilled part moved out of a field of a value that dies field by field

```
    def m(deinit self):    # fields a: In (x: C, y: C), then b: C
        print("x", self.a.x.id)
        self.a.x = C(9)
        take(self.a.x^)
        print("tail", self.b.id)
```

The compiler accepts a method that refills a part inside a field of
`deinit self` and then moves it out, and destroys the rest of the field
on its own: `x 1`, `drop 1`, `drop 2`, `take 9`, `drop 9`, `tail 3`,
`drop 3`. The specification rejects the program, since the field would
end partly destroyed. Without the refill, both reject the move
([#1002](https://github.com/pmatos/mojo-grimoire/issues/1002)).
